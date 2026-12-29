"""Reproduce the corpus counts and reconstruct the seven Figure 1 solutions.

Input is the unmodified public JSONL file. This script uses no network or Lean.
Review the seven generated Lean files before checking them in a Mathlib project.
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

RELEASE_SHA256 = "0df6543e2bc6038adc3c48a75c7833c5bb9b4e290e53e46ada413e1315cbcd7f"
FIRST_ID = "d63e484b3cd029881235d952013253902a0fe2687546bd8c9d3f5c96cf14f634"
TARGET = "norm_zpow_sub_one_le"
NS = "GlobalTheory.UnitNormPowerSubOne"
COUNTS = {
    "whole": (3976, 6176),
    "plan": (514, 1186),
    "resume": (263, 630),
    "discover": (21, 44),
    "repair": (8, 22),
}


def sha(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def read_prompt(user):
    if user.startswith("```lean\n"):
        context, mark, tail = user[len("```lean\n") :].rpartition("?PROOF")
        if not mark or tail.strip() != "```":
            raise ValueError("Unexpected whole-proof prompt")
        return "whole", context.strip(), None
    _, mark, encoded = user.partition("Task input (data):\n")
    if not mark:
        raise ValueError("Expected a process prompt")
    data = json.loads(encoded)
    return data["task"], data["context"].strip(), data.get("proof_prefix")


def recover(kind, prefix, assistant):
    _, mark, final = assistant.rpartition("</think>")
    if not mark or not final.strip():
        raise ValueError("Missing answer")
    if kind == "whole":
        return final.strip()
    if kind == "resume":
        return prefix + json.loads(final)["completion"]
    if kind == "plan":
        return json.loads(final)["proof"]
    raise ValueError("Only whole, resume and plan occur in Figure 1")


def collect(path):
    ids = set()
    exercises = {k: Counter() for k in COUNTS}
    contexts = set()
    focus = None
    examples = []
    file_hash = hashlib.sha256()
    with path.open("rb") as f:
        for line_num, raw in enumerate(f, 1):
            file_hash.update(raw)
            row = json.loads(raw)
            rid = row["id"]
            if rid in ids:
                raise ValueError("Duplicate row ID")
            ids.add(rid)
            messages = row["messages"]
            if [x["role"] for x in messages] != ["system", "user", "assistant"]:
                raise ValueError("Unexpected message order")
            kind, context, prefix = read_prompt(messages[1]["content"])
            # The public release has only messages and id. Group identical
            # input messages, then group contexts after removing the answer slot.
            task = sha(json.dumps(messages[:2], sort_keys=True, ensure_ascii=False))
            exercises[kind][task] += 1
            contexts.add(sha(context))
            if line_num == 1:
                if rid != FIRST_ID or TARGET not in context:
                    raise ValueError("Unexpected first row. Use the original release order.")
                focus = context
            if context == focus:
                term = recover(kind, prefix, messages[2]["content"])
                src = f"{context} {term}\n\n#print axioms {TARGET}\nend {NS}\n"
                name = f"{kind}_{rid[:12]}.lean"
                example = dict(id=rid, kind=kind, line=line_num, file=name, source_sha256=sha(src))
                examples.append((example, src))
    if file_hash.hexdigest() != RELEASE_SHA256:
        raise ValueError("File digest mismatch. Download the original train.messages.jsonl.")
    counts = {k: (len(group), sum(group.values())) for k, group in exercises.items()}
    multi = sum(n > 1 for group in exercises.values() for n in group.values())
    if counts != COUNTS or (len(ids), len(contexts), multi) != (8058, 4139, 2561):
        raise ValueError("The reconstructed corpus counts differ from the paper")
    if Counter(x["kind"] for x, _ in examples) != {"whole": 2, "resume": 3, "plan": 2}:
        raise ValueError("Unexpected Figure 1 group")
    report = dict(
        file_sha256=file_hash.hexdigest(),
        context_count=len(contexts),
        exercises=sum(len(t) for t in exercises.values()),
        demonstrations=len(ids),
        multi_solution_exercises=multi,
        by_kind={k: dict(exercises=n, demonstrations=m) for k, (n, m) in counts.items()},
        figure1=[x for x, _ in examples],
    )
    return report, examples


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("train", type=Path)
    parser.add_argument("--out", type=Path, default=Path("build/figure1"))
    args = parser.parse_args()
    report, examples = collect(args.train)
    args.out.mkdir(parents=True, exist_ok=True)
    for info, src in examples:
        (args.out / info["file"]).write_bytes(src.encode("utf-8"))
    (args.out / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(
        f"{report['context_count']} contexts, {report['exercises']} exercises, "
        f"{report['demonstrations']} demonstrations"
    )
    print(f"{report['multi_solution_exercises']} exercises with multiple solutions")
    print(f"Wrote {len(examples)} Lean files and report.json to {args.out}. No proofs executed.")


if __name__ == "__main__":
    main()
