"""Offline checks. The teacher test uses a loopback fixture and no account."""

from __future__ import annotations

import argparse
import contextlib
from http.server import BaseHTTPRequestHandler, HTTPServer
import io
import json
from pathlib import Path
import tempfile
import threading
import unittest

import paper_example as paper
import pipeline as p
import sample as s


class ReleaseTests(unittest.TestCase):
    def test_context_and_suffix(self):
        context = "theorem t : True :="
        whole = "```lean\n" + context + " ?PROOF\n```"
        data = {"task": "resume", "context": context, "proof_prefix": "by\n"}
        process = "Continue.\n\nTask input (data):\n" + json.dumps(data)
        kind, prefix, head = paper.read_prompt(process)
        self.assertEqual(paper.read_prompt(whole), ("whole", prefix, None))
        candidate = "summary</think>\n\n" + json.dumps({"completion": "  exact True.intro\n"})
        self.assertEqual(paper.recover(kind, head, candidate), "by\n  exact True.intro\n")
        with self.assertRaises(ValueError):
            paper.recover(kind, head, "incomplete")

    def test_release_manifest(self):
        report = json.loads((p.HERE / "examples" / "figure1.json").read_text())
        self.assertEqual(report["file_sha256"], paper.RELEASE_SHA256)
        self.assertEqual(report["figure1"][0]["id"], paper.FIRST_ID)
        self.assertEqual(len({r["source_sha256"] for r in report["figure1"]}), 7)
        self.assertEqual(sum(v["exercises"] for v in report["by_kind"].values()), 4782)
        self.assertEqual(sum(v["demonstrations"] for v in report["by_kind"].values()), 8058)


class ExampleTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.folder = Path(temp.name)
        p.run(p.EXAMPLE, cls.folder, "demo")
        cls.tasks = {x["kind"]: x for x in p.read_rows(cls.folder / "tasks.jsonl")}
        cls.records = p.read_rows(cls.folder / "candidates.jsonl")
        cls.audit = p.read_rows(cls.folder / "receipts.jsonl")
        cls.sft = p.read_rows(cls.folder / "train.messages.jsonl")

    def test_controls(self):
        p.check_demo(self.audit, self.sft)
        self.assertIn("expected one proof term", self.audit[10]["diagnostic"])
        self.assertIn("rfl", self.audit[7]["diagnostic"])
        self.assertEqual(set(self.tasks), set(p.SCHEMAS))

    def test_public_prompts(self):
        for kind, task in self.tasks.items():
            text = task["messages"][1]["content"]
            self.assertIn("?PROOF", text)
            self.assertNotIn("rw [← Nat.add_assoc, step, Nat.add_assoc]", text)
            self.assertNotIn('"used":', text)
            self.assertEqual(task["prompt_sha256"], p.digest(task["messages"]))
            if kind == "resume":
                self.assertIn("have step", text)
                self.assertIn("⊢", text)

    def test_receipt_join(self):
        lookup = {row["id"]: row for row in self.sft}
        self.assertEqual(len(lookup), 7)
        for receipt in self.audit:
            if not receipt["accepted"]:
                self.assertNotIn("row_id", receipt)
                continue
            row = lookup[receipt["row_id"]]
            task = self.tasks[receipt["kind"]]
            self.assertEqual(row["id"], p.digest(row["messages"]))
            self.assertEqual(task["type_sha256"], receipt["type_sha256"])
            self.assertEqual(task["messages"], row["messages"][:2])
            self.assertEqual(row["messages"][-1]["role"], "assistant")
            self.assertEqual(receipt["axioms"], [])

    def test_exact_completion(self):
        resume = self.tasks["resume"]
        tail = "  exact Nat.add_left_comm a b c\n"
        full = p.assemble(resume, {"completion": tail})
        self.assertTrue(full.endswith("\n" + tail))
        self.assertIn("have step", full)

    def test_filter(self):
        for answer in ("by native_decide", "by run_tac skip", "p2rl_capture_goals"):
            with self.assertRaises(ValueError):
                p.assemble(self.tasks["whole"], answer)
        with self.assertRaises(ValueError):
            p.assemble(self.tasks["plan"], {"proof": "rfl", "extra": "rfl"})

    def test_failed_reference(self):
        source = self.folder / "Bad.lean"
        source.write_text("import Lean\ntheorem bad : False := by sorry\n")
        with self.assertRaisesRegex(ValueError, "sorryAx"):
            p.run(source, self.folder / "bad", "mine")

    def test_no_accidental_overwrite(self):
        with self.assertRaises(ValueError):
            p.run(p.EXAMPLE, self.folder, "mine")
        with self.assertRaises(ValueError):
            p.run(p.EXAMPLE, self.folder, "verify", self.folder / "tasks.jsonl")

    def test_provider(self):
        task = self.tasks["whole"]
        fixture = {"explanation": "Left commutativity.", "answer": "Nat.add_left_comm a b c"}
        body = {
            "choices": [
                {
                    "finish_reason": "stop",
                    "message": {
                        "role": "assistant",
                        "content": p.compact(fixture),
                        "reasoning_content": "not for the dataset",
                    },
                }
            ]
        }
        self.assertEqual(s.public_response(task, body), fixture)
        body["choices"][0]["finish_reason"] = "length"
        with self.assertRaises(ValueError):
            s.public_response(task, body)
        body["choices"][0]["finish_reason"] = "stop"
        body["choices"][0]["message"]["content"] = '{"answer":"1","answer":"2","explanation":"x"}'
        with self.assertRaises(ValueError):
            s.public_response(task, body)

    def test_teacher_round_trip(self):
        queries = []
        example = self.records[0]
        public = {k: example[k] for k in ("answer", "explanation")}

        class Fixture(BaseHTTPRequestHandler):
            def log_message(self, *_args):
                pass

            def do_POST(self):
                queries.append(
                    (self.path, json.loads(self.rfile.read(int(self.headers["Content-Length"]))))
                )
                response = p.compact(
                    {
                        "choices": [
                            {
                                "finish_reason": "stop",
                                "message": {
                                    "role": "assistant",
                                    "content": p.compact(public),
                                    "reasoning_content": "ignored",
                                },
                            }
                        ]
                    }
                ).encode()
                self.send_response(200)
                self.send_header("Content-Length", str(len(response)))
                self.end_headers()
                self.wfile.write(response)

        with HTTPServer(("127.0.0.1", 0), Fixture) as server:
            args = argparse.Namespace(
                base_url=f"http://127.0.0.1:{server.server_port}/v1",
                model="fixture",
                tasks=self.folder / "tasks.jsonl",
                out=self.folder / "api.jsonl",
                limit=1,
                draws=1,
                max_tokens=1024,
                timeout=10,
            )
            thread = threading.Thread(target=server.serve_forever, daemon=True)
            thread.start()
            try:
                with contextlib.redirect_stdout(io.StringIO()):
                    for _ in range(2):
                        self.assertEqual(s.sample(args, "inert-fixture"), 0)
            finally:
                server.shutdown()
                thread.join()
        self.assertEqual(len(queries), 1)
        self.assertEqual(queries[0][0], "/v1/chat/completions")
        self.assertNotIn("have step", p.compact(queries[0][1]))
        self.assertNotIn("ignored", args.out.read_text())
        self.assertNotIn("inert-fixture", args.out.read_text())
        p.run(p.EXAMPLE, self.folder / "back", "verify", args.out)
        self.assertEqual(p.read_rows(self.folder / "back/train.messages.jsonl"), self.sft[:1])

    def test_url(self):
        for url in [
            "http://example.org",
            "https://user@provider.example/",
            "https://host/path?token=x",
        ]:
            with self.assertRaises(ValueError):
                s.endpoint(url)
        self.assertEqual(
            s.endpoint("https://example.org/v1/"), "https://example.org/v1/chat/completions"
        )


if __name__ == "__main__":
    unittest.main()
