"""Optional Chat Completions client. Writes candidates and never executes them."""

from __future__ import annotations

import argparse
import ipaddress
import json
import os
from pathlib import Path
import re
import sys
import urllib.error
import urllib.parse
import urllib.request

from pipeline import SCHEMAS, assemble, compact, digest, read_rows

WRAPPER = (
    "For this sampling call, put the entire answer requested above in the answer field of "
    "one JSON object. Use a string for the complete term or a nested object for structured "
    "answers. Also include explanation, a short mathematical justification suitable for a "
    "reader. Return only these two fields. Do not include private reasoning, tags or Markdown."
)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        return None


def loopback(host):
    try:
        return ipaddress.ip_address(host).is_loopback
    except ValueError:
        return host == "localhost"


def endpoint(base):
    url = urllib.parse.urlsplit(base)
    if (
        not url.hostname
        or url.username is not None
        or url.password is not None
        or url.query
        or url.fragment
    ):
        raise ValueError("Provide a base URL without credentials, query or fragment.")
    if url.scheme != "https" and not (loopback(url.hostname) and url.scheme == "http"):
        raise ValueError("HTTP is supported only on loopback. Use HTTPS for a remote teacher.")
    return base.rstrip("/") + "/chat/completions"


def request_body(task, model, max_tokens):
    messages = task["messages"]
    if task["kind"] not in SCHEMAS or digest(messages) != task["prompt_sha256"]:
        raise ValueError("Task prompt fingerprint mismatch.")
    if [m["role"] for m in messages] != ["system", "user"]:
        raise ValueError("Expected system and user roles only.")
    return {
        "model": model,
        "max_tokens": max_tokens,
        "stream": False,
        "messages": [
            messages[0],
            {"role": "user", "content": messages[1]["content"] + "\n\n" + WRAPPER},
        ],
    }


def distinct(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Repeated JSON key")
    return obj


def public_response(task, payload):
    item = payload["choices"][0]
    message = item["message"]
    if (
        item["finish_reason"] != "stop"
        or message["role"] != "assistant"
        or message.get("tool_calls")
    ):
        raise ValueError("No complete assistant response")
    # Read only public content. Never transfer provider-specific reasoning fields.
    result = json.loads(message["content"], object_pairs_hook=distinct)
    if not isinstance(result, dict) or set(result) != {"explanation", "answer"}:
        raise ValueError("Unexpected response schema")
    exp = result["explanation"]
    if not isinstance(exp, str) or not exp.strip() or len(exp) > 4000:
        raise ValueError("Expected a short explanation")
    if re.search(r"</?(?:think|analysis)>|<\|[^>]*\|>", compact(result), re.I):
        raise ValueError("Reserved token")
    assemble(task, result["answer"])
    return result


def sample(args, key):
    url = endpoint(args.base_url)
    # Never send local fixture requests or a local teacher's credentials to a proxy.
    proxy = (
        urllib.request.ProxyHandler({})
        if loopback(urllib.parse.urlsplit(url).hostname)
        else urllib.request.ProxyHandler()
    )
    client = urllib.request.build_opener(proxy, NoRedirect)
    tasks = read_rows(args.tasks)
    if args.limit is not None:
        tasks = tasks[: args.limit]
    args.out.parent.mkdir(exist_ok=True, parents=True)
    if args.tasks.resolve() == args.out.resolve():
        raise ValueError("Use separate paths for prompts and candidates")
    completed = {r["request_id"] for r in read_rows(args.out)} if args.out.exists() else set()
    added, skipped, failed = 0, 0, 0
    with args.out.open("a", encoding="utf-8") as out:
        for t in tasks:
            body = request_body(t, args.model, args.max_tokens)
            req = urllib.request.Request(
                url,
                data=compact(body).encode(),
                headers={"Content-Type": "application/json", "Authorization": "Bearer " + key},
            )
            for draw in range(args.draws):
                rid = digest([url, t["id"], body, draw])
                if rid in completed:
                    skipped += 1
                    continue
                try:
                    with client.open(req, timeout=args.timeout) as response:
                        raw = response.read(4_000_001)
                        if len(raw) > 4_000_000:
                            raise ValueError("Oversized response")
                    result = public_response(t, json.loads(raw, object_pairs_hook=distinct))
                except (KeyError, IndexError, ValueError, TypeError, OSError) as exc:
                    failed += 1
                    # Neither backend diagnostics nor the response body belongs in logs.
                    code = (
                        exc.code if isinstance(exc, urllib.error.HTTPError) else type(exc).__name__
                    )
                    print(f"{t['kind']} draw {draw + 1} skipped ({code})", file=sys.stderr)
                    if code in (401, 403, 429):
                        return 1
                    continue
                out.write(
                    compact(
                        dict(
                            result,
                            request_id=rid,
                            model=args.model,
                            draw=draw,
                            task_id=t["id"],
                            prompt_sha256=t["prompt_sha256"],
                        )
                    )
                    + "\n"
                )
                out.flush()
                completed.add(rid)
                added += 1
    print(
        f"{added} new candidates, {skipped} already present, {failed} failed. No proofs executed."
    )
    return int(failed > 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tasks", type=Path, required=True)
    parser.add_argument("--base-url", required=True)
    parser.add_argument("--model", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--limit", type=int, help="number of tasks from the beginning of the file")
    parser.add_argument("--draws", type=int, default=1)
    parser.add_argument("--max-tokens", type=int, default=32768)
    parser.add_argument("--timeout", type=int, default=300)
    cfg = parser.parse_args()
    if min(cfg.draws, cfg.max_tokens, cfg.timeout, cfg.limit if cfg.limit is not None else 1) < 1:
        parser.error("Use positive limits")
    key = os.environ.get("TEACHER_API_KEY")
    if not key:
        parser.error("Set TEACHER_API_KEY in this process only")
    raise SystemExit(sample(cfg, key))


if __name__ == "__main__":
    main()
