"""Small, offline-first Lean 4 proof data pipeline. Python 3.10+, standard library."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import select
import secrets
import signal
import subprocess
import textwrap
import time

HERE = Path(__file__).resolve().parent
EXAMPLE = HERE / "examples/Swap.lean"
SCHEMAS = {
    "whole": None,
    "plan": {"proof"},
    "resume": {"completion"},
    "discover": {"proposition", "proof", "continuation"},
    "repair": {"proof"},
}
INSTRUCTIONS = {
    "plan": "Use any helpful candidate declarations. Return a JSON object with the complete Lean proof term in proof.",
    "resume": "Return a JSON object with completion. It is appended to proof_prefix verbatim. Keep the required indentation.",
    "discover": "Propose a local lemma, prove it, then use it to close the target. Return JSON strings proposition, proof and continuation. The lemma is bound to p2_bridge. Use it in the continuation tactics.",
    "repair": "Use the diagnostic to fix the broken proof. Return a JSON object with the full corrected proof term in proof.",
}
SYSTEM = (
    "You are proving a theorem in Lean 4. Preserve the target. Do not introduce axioms, "
    "use sorry or admit, invoke native_decide, or add commands. Follow the requested format."
)


def compact(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False)


def digest(x):
    return hashlib.sha256((x if isinstance(x, str) else compact(x)).encode("utf-8")).hexdigest()


def read_rows(path):
    with Path(path).open(encoding="utf-8") as f:
        return [json.loads(line) for line in f if line.strip()]


def emit(path, rows):
    path = Path(path)
    tmp = path.with_suffix(path.suffix + ".tmp")
    with tmp.open("w", encoding="utf-8") as f:
        for row in rows:
            f.write(compact(row) + "\n")
    tmp.replace(path)


class Lean:
    """One trusted import environment, new declarations for each replay."""

    def __init__(self, path, timeout=120, sandbox=False):
        self.path = Path(path).resolve()
        self.timeout = timeout
        self.buffer = b""
        self.process = None
        self.container = "riemann-replay-" + secrets.token_hex(8) if sandbox else None

    def __enter__(self):
        args = [
            "lean",
            "--run",
            str(HERE / "Replay.lean"),
            str(self.path),
            str(HERE / "Guard.lean"),
        ]
        if self.container:
            args = [
                "docker",
                "run",
                "--rm",
                "-i",
                "--name",
                self.container,
                "--pull=never",
                "--network=none",
                "--read-only",
                "--cap-drop=ALL",
                "--user=65534:65534",
                "--security-opt=no-new-privileges",
                "--pids-limit=256",
                "--cpus=2",
                "--memory=6g",
                "--tmpfs=/tmp:rw,noexec,nosuid,nodev,size=64m",
                "--env=LEAN_NUM_THREADS=2",
                "--env=LEAN_SYSROOT=/lean",
                "--env=PATH=/lean/bin:/usr/bin:/bin",
                "riemann8k-replay:4.33.1",
            ]
        self.process = subprocess.Popen(
            args, stdin=subprocess.PIPE, stdout=subprocess.PIPE, start_new_session=True
        )
        try:
            if self.container:
                self.process.stdin.write(
                    (compact(self.path.read_bytes().decode("utf-8")) + "\n").encode()
                )
                self.process.stdin.flush()
            if self.response() != {"ready": True}:
                raise RuntimeError("Lean did not initialize")
        except BaseException:
            self.close()
            raise
        return self

    def response(self):
        stop = time.monotonic() + self.timeout
        fd = self.process.stdout.fileno()
        while b"\n" not in self.buffer:
            if not select.select([fd], [], [], max(0, stop - time.monotonic()))[0]:
                raise TimeoutError("Lean worker timed out")
            chunk = os.read(fd, 65536)
            if not chunk:
                raise RuntimeError("Lean worker stopped before returning a verdict")
            self.buffer += chunk
            if len(self.buffer) > 16_000_000:
                raise RuntimeError("Lean response too large")
        line, self.buffer = self.buffer.split(b"\n", 1)
        try:
            return json.loads(line)
        except ValueError as ex:
            raise RuntimeError(
                "Unexpected output from Lean: " + line.decode(errors="replace")[:320]
            ) from ex

    def ask(self, ident, src, candidate=None):
        data = {
            "source": src,
            "id": ident,
            "candidate": candidate or "",
            "isCandidate": candidate is not None,
        }
        self.process.stdin.write((compact(data) + "\n").encode())
        self.process.stdin.flush()
        result = self.response()
        if result.get("id") != ident:
            raise RuntimeError("Lean response did not match the request")
        return result["verdict"]

    def close(self):
        p = self.process
        if p is None:
            return
        try:
            p.stdin.close()
            p.wait(timeout=3)
        except (BrokenPipeError, subprocess.TimeoutExpired):
            if self.container:
                subprocess.run(
                    ["docker", "rm", "-f", self.container], capture_output=True, timeout=30
                )
            if p.poll() is None:
                os.killpg(p.pid, signal.SIGKILL)
                p.wait()
        finally:
            p.stdout.close()

    def __exit__(self, *_):
        self.close()


def task(kind, fields, context, type_id):
    uid = digest([kind, context, type_id, fields])
    if kind == "whole":
        user = (
            "Replace ?PROOF with one complete Lean proof term. Return only the term.\n\n" + context
        )
    else:
        payload = {"id": uid, "task": kind, "context": context, **fields}
        user = INSTRUCTIONS[kind] + "\n\nTask input (data):\n" + compact(payload)
    messages = [{"role": "system", "content": SYSTEM}, {"role": "user", "content": user}]
    return {
        "id": uid,
        "kind": kind,
        "type_sha256": type_id,
        "messages": messages,
        "prompt_sha256": digest(messages),
    }


def mine(path, worker):
    source = path.read_bytes()
    text = source.decode("utf-8")
    if "?PROOF" in text or "p2rl_" in text:
        raise ValueError("Source contains a reserved marker")
    ref = worker.ask("reference", text)
    if "error" in ref:
        raise ValueError("Reference did not replay: " + ref["error"])
    lo, hi = ref["start"], ref["stop"]
    prefix = source[:lo].decode()
    proof = source[lo:hi].decode()
    if source[hi:].strip():
        raise ValueError(
            "The source must end with the proof. Move trailing comments above the theorem."
        )
    context = prefix + "?PROOF"
    type_id = digest(ref["type"])
    tasks = {}

    def add(kind, **fields):
        record = task(kind, fields, context, type_id)
        tasks[record["id"]] = record

    def probe(name, term):
        return worker.ask(name, prefix + term + "\n", term)

    def capture(head, tail):
        v = probe("goals", head + "  p2rl_capture_goals\n" + tail)
        return v.get("goals") if v.get("type") == ref["type"] else None

    add("whole")
    # Hints are real direct theorem dependencies mixed with nearby declarations.
    hints = [{k: h[k] for k in ("name", "signature")} for h in ref["hints"]]
    if hints:
        add("plan", candidates=sorted(hints, key=digest))
    # A line boundary is only a proposal. Replay with a goal-capture tactic
    # decides if it is a valid continuation point.
    lines = proof.splitlines(keepends=True)
    if len(lines) > 2 and lines[0].strip() == "by":
        boundaries = [i for i in range(2, len(lines)) if re.match(r"^  \S", lines[i])]
        for i in sorted(boundaries, key=lambda x: abs(2 * x - len(lines)))[:8]:
            head, tail = "".join(lines[:i]), "".join(lines[i:])
            if not head.endswith("\n") or tail.strip().startswith("--"):
                continue
            goals = capture(head, tail)
            if goals:
                add("resume", proof_prefix=head, goals=goals)
                break
    root = "by\n"
    goals = capture(root, "  exact (\n" + textwrap.indent(proof, "    ") + "\n  )")
    if goals:
        add("discover", proof_prefix=root, goals=goals)
    broken = "by\n  rfl"
    failure = probe("repair", broken)
    if failure.get("error"):
        add("repair", broken_proof=broken, diagnostic=failure["error"])
    return tasks, prefix, ref


def assemble(record, answer):
    kind = record["kind"]
    if kind == "whole":
        if not isinstance(answer, str):
            raise ValueError("whole_answer_must_be_a_term")
        fields = [answer]
    else:
        if not isinstance(answer, dict) or set(answer) != SCHEMAS[kind]:
            raise ValueError("answer_schema")
        fields = list(answer.values())
    for s in fields:
        if not isinstance(s, str) or not s.strip():
            raise ValueError("missing_answer_field")
        if len(s.encode()) > 128_000 or any(ord(c) < 32 and c not in "\r\n\t" for c in s):
            raise ValueError("invalid_field")
        if "p2rl_" in s or "ProofToRLProcessGuard" in s:
            raise ValueError("reserved_name")
        if re.search(
            r"\b(?:native_decide|run_tac|run_elab|unsafe|set_option|implemented_by)\b|#(?:eval|check|print)",
            s,
        ):
            raise ValueError("unsupported_construct")
    if kind == "whole":
        return answer.strip()
    if kind in ("plan", "repair"):
        return answer["proof"].strip()
    data = json.loads(record["messages"][1]["content"].split("Task input (data):\n", 1)[1])
    head = data["proof_prefix"]
    if kind == "resume":
        return head + answer["completion"]
    # Parse the proposed statement and proof as isolated terms. Escaping both
    # fields prevents a comment from swallowing the continuation guard.
    prop = "p2rl_term% " + compact(answer["proposition"])
    term = "p2rl_term% " + compact(answer["proof"])
    rest = textwrap.indent(textwrap.dedent(answer["continuation"]).rstrip(), "    ")
    return (
        head
        + f"  have p2_bridge : ({prop} : Prop) := {term}\n  p2rl_guard_use p2_bridge =>\n"
        + rest
    )


def evaluate(tasks, prefix, ref, candidates, lean):
    accepted, receipts, seen = [], [], set()
    for j, c in enumerate(candidates):
        r = {"attempt": j, "candidate_sha256": digest(c), "accepted": False}
        receipts.append(r)
        if (
            not isinstance(c, dict)
            or not isinstance(c.get("task_id"), str)
            or c["task_id"] not in tasks
        ):
            r["reason"] = "unknown_task"
            continue
        rec = tasks[c["task_id"]]
        r.update(task_id=rec["id"], kind=rec["kind"], prompt_sha256=rec["prompt_sha256"])
        if c.get("prompt_sha256") != rec["prompt_sha256"]:
            r["reason"] = "prompt_mismatch"
            continue
        explanation = c.get("explanation")
        if not isinstance(explanation, str) or not explanation.strip():
            r["reason"] = "missing_explanation"
            continue
        answer = c.get("answer")
        if re.search(r"</?(?:think|analysis)>|<\|[^>]*\|>", explanation + compact(answer), re.I):
            r["reason"] = "reserved_chat_token"
            continue
        try:
            term = assemble(rec, answer)
        except ValueError as ex:
            r["reason"] = str(ex)
            continue
        # A parser range ends before trailing whitespace. Keep the original
        # completion intact in the SFT record and ignore that space only here.
        term = term.rstrip()
        result = lean.ask(f"try-{j}", prefix + term + "\n", term)
        r["term_sha256"] = digest(term)
        if "error" in result:
            r.update(reason="lean_rejected", diagnostic=result["error"])
            continue
        if result["name"] != ref["name"] or result["type"] != ref["type"]:
            r["reason"] = "target_changed"
            continue
        if result["start"] != ref["start"] or result["stop"] != ref["start"] + len(term.encode()):
            r["reason"] = "unexpected_proof_boundary"
            continue
        if re.search(r"\b(?:sorry|admit|sorryAx)\b", term):
            r["reason"] = "placeholder"
            continue
        final = answer if isinstance(answer, str) else compact(answer)
        content = "<think>\n" + explanation.strip() + "\n</think>\n\n" + final
        messages = rec["messages"] + [{"role": "assistant", "content": content}]
        row_id = digest(messages)
        if row_id in seen:
            r["reason"] = "duplicate_conversation"
            continue
        seen.add(row_id)
        r.update(
            accepted=True,
            reason="accepted",
            axioms=result["axioms"],
            type_sha256=digest(result["type"]),
            row_id=row_id,
        )
        accepted.append({"id": row_id, "messages": messages})
    return accepted, receipts


def run(path, dest, mode, candidates=None, timeout=120, sandbox=False):
    if timeout <= 0:
        raise ValueError("Use a positive timeout")
    outputs = {"tasks.jsonl", "train.messages.jsonl", "receipts.jsonl", "summary.json"}
    if mode == "demo":
        outputs.add("candidates.jsonl")
    if any(
        (dest / name).resolve() in (path.resolve(), candidates and candidates.resolve())
        for name in outputs
    ):
        raise ValueError("Do not overwrite input files")
    if mode == "mine" and any(
        (dest / name).exists()
        for name in ("summary.json", "train.messages.jsonl", "receipts.jsonl")
    ):
        raise ValueError(
            "A previous verification exists here. Choose a new --out directory for mining."
        )
    with Lean(path, timeout, sandbox) as worker:
        tasks, prefix, ref = mine(path, worker)
        dest.mkdir(exist_ok=True, parents=True)
        emit(dest / "tasks.jsonl", tasks.values())
        print(f"{ref['name']}: {len(tasks)} tasks ({', '.join(t['kind'] for t in tasks.values())})")
        if mode == "mine":
            return
        records = read_rows(candidates or HERE / "examples/candidates.jsonl")
        if mode == "demo":
            records = bind_examples(tasks, records)
            emit(dest / "candidates.jsonl", records)
        good, log = evaluate(tasks, prefix, ref, records, worker)
        emit(dest / "train.messages.jsonl", good)
        emit(dest / "receipts.jsonl", log)
        audit = {
            "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "reference_axioms": ref["axioms"],
            "type_sha256": digest(ref["type"]),
            "tasks": len(tasks),
            "attempts": len(log),
            "accepted": len(good),
            "rejected": len(log) - len(good),
        }
        (dest / "summary.json").write_text(json.dumps(audit, indent=2) + "\n")
        print(f"{len(good)} accepted, {len(log) - len(good)} rejected. Output in {dest}")
        if mode == "demo":
            check_demo(log, good)


def bind_examples(tasks, items):
    kinds = {t["kind"]: t for t in tasks.values()}
    if set(kinds) != set(SCHEMAS):
        raise RuntimeError("Missing one of the five demo tasks")
    rows = []
    for item in items:
        rec = kinds[item["kind"]]
        fingerprint = rec["prompt_sha256"] if not item.get("stale") else "0" * 64
        rows.append(
            dict(
                task_id=rec["id"],
                prompt_sha256=fingerprint,
                answer=item["answer"],
                explanation=item["explanation"],
            )
        )
    return rows


def check_demo(log, good):
    expected = [True] * 7 + [False] * 6
    if [v["accepted"] for v in log] != expected or len(good) != 7:
        raise RuntimeError("Unexpected demo result. Inspect the receipts before using any output.")
    if [v["reason"] for v in log[7:]] != ["lean_rejected"] * 4 + [
        "duplicate_conversation",
        "prompt_mismatch",
    ]:
        raise RuntimeError("The rejection controls did not fail as expected")
    if not any("does not use" in r.get("diagnostic", "") for r in log):
        raise RuntimeError("The local lemma guard did not fire")
    if not any("sorryAx" in r.get("diagnostic", "") for r in log):
        raise RuntimeError("The axiom check did not fire")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["demo", "mine", "verify"])
    parser.add_argument("--source", type=Path, help="trusted Lean file with a single theorem")
    parser.add_argument("--candidates", type=Path)
    parser.add_argument("--out", type=Path, default=Path("build"))
    parser.add_argument("--timeout", type=int, default=120, help="per Lean request, in seconds")
    engine = parser.add_mutually_exclusive_group()
    engine.add_argument("--sandbox", action="store_true", help="use the isolated Linux Lean image")
    engine.add_argument(
        "--trusted-local",
        action="store_true",
        help="use host Lean only for reviewed, trusted files",
    )
    cfg = parser.parse_args()
    if cfg.command == "demo" and (cfg.source or cfg.candidates):
        parser.error("demo uses the supplied example only")
    if cfg.command != "demo" and not cfg.source:
        parser.error("provide --source")
    if (cfg.command == "verify") != bool(cfg.candidates):
        parser.error("--candidates is required only with verify")
    sandbox = cfg.sandbox or (cfg.command == "verify" and not cfg.trusted_local)
    run(cfg.source or EXAMPLE, cfg.out, cfg.command, cfg.candidates, cfg.timeout, sandbox)


if __name__ == "__main__":
    main()
