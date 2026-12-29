# From a Lean theorem to verified chat data

Start with [Swap.lean](examples/Swap.lean). It proves that swapping the first two summands leaves the sum unchanged. This example lets you see which parts of a proof a teacher receives, which parts it supplies, and why some solutions never reach the training file.

## Run the offline example

Use Linux or macOS with Python 3.10+ and Lean 4.33.1. The Python scripts use only the standard library. If you use [elan](https://github.com/leanprover/elan), the included `lean-toolchain` selects the version. Install it once with `elan toolchain install leanprover/lean4:v4.33.1`. Run the following in this directory.

```bash
lean --version
python3 pipeline.py demo
cat build/summary.json
```

```text
swapLeading: 5 tasks (whole, plan, resume, discover, repair)
7 accepted, 6 rejected. Output in build
```

The offline run uses [13 hand-written candidates](examples/candidates.jsonl). These are small test cases, separate from the seven solutions to the ultrametric theorem in the [paper example](../README.md#how-one-theorem-becomes-several-exercises). No API key, GPU, Mathlib checkout or dataset download is needed for the demo.

### What changes between tasks?

| Task | Given to the teacher | Expected answer |
| --- | --- | --- |
| `whole` | Imports and theorem with `?PROOF` | A Lean proof term, for example `Nat.add_left_comm a b c` |
| `plan` | Target plus real declaration signatures | JSON with `proof` |
| `resume` | Target, proof prefix and Lean goals at a valid cut | JSON with `completion`, including the indentation |
| `discover` | Target and its initial goals | JSON with `proposition`, `proof` and `continuation` using `p2_bridge` |
| `repair` | Target, a failing proof and Lean's diagnostic | JSON with a corrected `proof` |

In the continuation task Lean has already accepted the first line.

```lean
by
  have step : a + b = b + a := Nat.add_comm a b
```

The model can now give just the missing tactics.

```json
{"completion":"  rw [← Nat.add_assoc, step, Nat.add_assoc]"}
```

The verifier appends this string to the prefix. In the discovery task it does more. The following candidate closes the goal, but the proof term of the continuation contains no reference to `p2_bridge`. The task therefore rejects it.

```json
{"proposition":"a = a","proof":"rfl","continuation":"exact Nat.add_left_comm a b c"}
```

### Inspect the result

| Under `build/` | Contents |
| --- | --- |
| `tasks.jsonl` | System and user messages, task ID, prompt and target fingerprints |
| `candidates.jsonl` | Demo answers bound to task IDs and prompt fingerprints |
| `receipts.jsonl` | One verdict per attempt in input order. Accepted entries include the axiom set and output row ID |
| `train.messages.jsonl` | Seven distinct chat records with `id` and `messages` |
| `summary.json` | Source and type fingerprints, reference axioms and counts |

```bash
python3 - <<'PY'
import json
for row in map(json.loads, open("build/receipts.jsonl", encoding="utf-8")):
    if not row["accepted"]:
        print(row["attempt"], row["reason"], row.get("diagnostic", "").split("\n")[0])
PY
```

The six negative controls cover a failed `rfl`, a proof depending on `sorryAx`, an unused intermediate lemma, an appended theorem, a duplicate conversation and a stale prompt ID. The last two are data checks. Lean alone cannot distinguish them.

Run `python3 -m unittest -v` for the offline integration tests. One test runs a temporary loopback HTTP fixture to exercise the optional client without making a provider request.

## Reproduce Figure 1

The [released training file](https://huggingface.co/datasets/WaltonFuture/Riemann-8K-SFT/tree/847019cf6c9fa077fb42225fb71547b48bc4b92c) lets you recover the actual seven proofs from Figure 1. Download the original `train.messages.jsonl` once (568 MB). The following commands run from `pipeline/`. Use the original JSONL to preserve its checksum and row order.

```bash
python3 paper_example.py /path/to/train.messages.jsonl
diff -u examples/figure1.json build/figure1/report.json
```

[paper_example.py](paper_example.py) reads one line at a time. It checks the release SHA-256, groups identical system and user messages, and compares the underlying contexts after removing the answer slot. The resulting **4,139 contexts, 4,782 exercises and 8,058 demonstrations** include **2,561 exercises** with multiple solutions. Contexts are compared as text, so this is a check of the released data and its grouping convention.

The first row identifies the target `norm_zpow_sub_one_le`. The script recovers two whole proofs, three continuations and two hinted proofs from rows with the same context. It writes one Lean file per solution, including the preceding declarations, plus a [report with row IDs, one-based line numbers and file digests](examples/figure1.json). The comparison should print nothing. The script never writes the teachers' reasoning or executes generated code.

To check the proofs after review, use an isolated Linux environment with Lean 4.33.1 and a built [Mathlib project at the paper revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From that project root, set `FIGURE` to the absolute path of the new `build/figure1` directory and run each proof separately.

```bash
for f in "$FIGURE"/*.lean; do
  lake env lean "$f" || exit 1
done
```

Each file prints the target's axiom dependencies. All seven passed in our replay with `propext`, `Classical.choice` and `Quot.sound`. Three files also produced non-fatal linter warnings about simplification. This checks the seven Figure 1 proofs only. The count audit above does not reverify the rest of the corpus.

## Bring a theorem

Use a **trusted** UTF-8 file with imports that make Lean's elaborator available (`import Lean` suffices), optional `open`, `variable` or `universe` commands and one public top-level theorem ending in `:=` and a complete proof. The target must be fresh in the imported modules. Leave out namespace blocks, `module` headers, local helper declarations and trailing comments. Imports and comments remain visible in the prompt. Remove any clues or private text before sampling.

```bash
python3 pipeline.py mine --source examples/Swap.lean --out build/my-tasks
```

The miner obtains proof offsets from Lean's parser, replays the reference and masks the proof. A hint list uses direct dependencies of the reference proof and nearby declarations, without indicating which ones were used. A continuation requires a replayable line boundary in a conventionally indented tactic proof. A repair task requires `rfl` to fail. The number of exercises depends on the theorem.

For a second example, [InverseStep.lean](examples/InverseStep.lean) isolates a negative-power identity. In a project with built Mathlib dependencies and the same Lean version, set `P` to this directory's absolute path, then run the following from the project root.

```bash
lake env python3 "$P/pipeline.py" mine --source "$P/examples/InverseStep.lean" --out "$P/build/inverse"
```

This example was tested with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The standalone worker below ships with Lean's own libraries. Additional project dependencies must be built into a matching worker before checking model output for such projects.

## Optional teacher sampling

[sample.py](sample.py) sends the selected tasks to a Chat Completions endpoint of your choice. Only run this on prompts you are permitted to share. Provider costs apply. Set `TEACHER_API_KEY` for the client process and supply `TEACHER_BASE_URL` (including the API version) and `TEACHER_MODEL`. HTTPS is required off loopback.

```bash
python3 sample.py --tasks build/my-tasks/tasks.jsonl \
  --base-url "$TEACHER_BASE_URL" --model "$TEACHER_MODEL" \
  --limit 1 --draws 1 --out build/teacher.jsonl
```

The client asks for a JSON envelope with a short public mathematical explanation and a task-specific answer. It reads only the completed answer from `message.content`, ignores provider reasoning fields, and never executes model output. Each row has `task_id`, `prompt_sha256`, `explanation` and `answer`. If you use a different sampler, copy the first two fields from the task (`task_id` is the task's `id`) and use the schema above for `answer`.

Remove `--limit 1` to cover the full input. Repeating the command skips successful request IDs already in the output file. Use one writer per file. A missing, truncated or malformed answer produces no candidate. Inspect the error count before retrying.

## Check candidates separately

Lean tactics can run code. Keep untrusted proofs away from credentials and personal files. Use a disposable Linux environment with a rootless container runtime. Review the source and build the worker from a trusted, unpacked **Linux** Lean 4.33.1 distribution matching the host architecture.

```bash
bash build-worker.sh /path/to/lean-4.33.1-linux
python3 pipeline.py demo --sandbox --out build/isolated
python3 pipeline.py verify --source examples/Swap.lean \
  --candidates build/teacher.jsonl --out build/verified
```

`verify` defaults to the container worker and fails if it is unavailable. The worker runs without network access, host volumes, credentials or capabilities. It has a read-only root, a small temporary filesystem, resource limits and a per-request timeout. It reuses a process for one batch. Each replay starts from the same imported Lean environment. Treat this as defense in depth. A hostile proof or buggy tactic can still compromise a worker or its verdicts. For high-assurance use, independently recheck outputs in fresh workers.

The offline demo and `mine` run the trusted inputs on the host by default. To replay **only the bundled, reviewed examples** on the host, use the following after `demo`.

```bash
python3 pipeline.py verify --trusted-local --source examples/Swap.lean \
  --candidates build/candidates.jsonl --out build/replayed
cmp build/train.messages.jsonl build/replayed/train.messages.jsonl
```

## What the checks establish

- [Replay.lean](Replay.lean) checks that the proof parses as one term, keeps the imports and theorem fixed, and returns proof byte offsets plus a structural representation of the elaborated type. The verifier compares that type to the reference, ignoring bound names and metadata.
- Transitive axiom dependencies must lie in `Classical.choice`, `propext` and `Quot.sound`. A term with a placeholder is rejected.
- [Guard.lean](Guard.lean) captures goals and checks that the elaborated continuation mentions the proposed lemma. This checks use, without claiming the lemma was indispensable.
- [pipeline.py](pipeline.py) binds answers to prompts and removes identical conversations. The assistant's `<think>` field contains an authored explanation in the demo. Lean verifies the formal proof only. Explanations still require their own review.

This is a compact reference implementation for a single theorem. It omits repository-wide dependency recovery, distributed teacher scheduling, production sampling budgets, corpus-level selection, training and benchmark runs. For the 8,058 released examples, use [Riemann-8K-SFT](https://huggingface.co/datasets/WaltonFuture/Riemann-8K-SFT).
