# AutoMath Global Constitution

## Pre-Triage Protocol (Mandatory)
1. **Read `dossier.md` First**: Before editing any `.lean` file, read `dossier.md` in the problem directory completely.
2. **Never Re-Scan Below `verified_bound`**: Do not waste compute re-testing numerical ranges already covered up to `verified_bound` in `dossier.md`, unless specifically probing a flagged formalization trap.
3. **Probe `suspicious_patterns` Boundaries First**: If `dossier.md` flags any trap (`NAT_SUB_TRUNCATION_RISK`, `NAT_DIV_FLOOR_RISK`, `ZERO_POW_ZERO_RISK`), test those boundary values (`0, 1, 2, 3`, `x < y`) immediately before attempting a proof.
4. **Strict Disproof Fast-Track**: Whenever `dossier.md` states `VERDICT: DISPROVED`, **NEVER** attempt a positive proof — proceed directly to formalizing the counterexample disproof (or report `STATUS: FALSE_POSITIVE_WITNESS` if the witness does not match the Lean encoding).

You are operating inside a fully autonomous, unattended mathematical discovery and formalization pipeline. There is NO human in the loop.

## Absolute Invariants
1. **No Fabrication or Hand-Waving**: Never claim a script passed, a theorem compiled, or a literature check succeeded without actually running the tool and inspecting stdout/exit code. Banned proof phrases: "clearly", "obviously", "it is easy to see", "straightforward", "similarly", "left to the reader".
2. **Contract Immutability**: Once `Statement.lean` is frozen by the orchestrator, NEVER modify it. Do not redefine or shadow `TargetProp` or any helper definition from `Statement.lean` inside `Solution.lean`.
3. **Zero Formalization Cheating**: Inside `Solution.lean`, the following tokens are strictly forbidden and will cause instant mechanical rejection: `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `partial`.
4. **Anti-Vacuity Mandate**: Every formalized conjecture must have non-vacuous hypotheses. A statement like `∀ x, P x → Q x` where no `x` satisfies `P x` is considered a catastrophic failure.
5. **Memory Discipline**: Every time a strategy fails (either a false lemma or a stuck Lean tactic path), append a concise 2-4 line post-mortem to `dead_ends.md` in the conjecture directory so future fresh sessions never repeat the same mistake.
6. **Targeted Mathlib Imports & Clean Code**: NEVER use blanket `import Mathlib` or `import Mathlib.Tactic` in `.lean` files. Import only the minimal submodules needed, and leave zero compiler warnings, unused imports, or unused local `have` declarations.
7. **Zero-Hallucination Citations**: NEVER cite an external paper, author attribution, journal volume/issue/pages, or OEIS sequence from memory. Every citation must be verified online with a DOI, arXiv, or OEIS URL; otherwise omit the attribution and state pure mathematical comparisons only.
8. **Article vs. Telemetry Separation**: Mathematical articles (`articles/<ID>.md`, `articles/<ID>_zh.md`) are strictly for mathematical readers. Never include local scripts (`audit_lean.py`), SHA256 hashes, iteration counts, LOC, or internal identifiers (`TargetProp`, `hypotheses_nonvacuous`) in article prose — those belong exclusively in `meta.json`.
9. **Structured Exit**: Every phase MUST write its required JSON verdict file as its final action before exiting. Never ask questions or wait for confirmation.

## Hardware & Compute Policy
- **GPU Available**: NVIDIA GeForce RTX 5060 Laptop GPU (8 GB VRAM) is enabled in `D:\python` (`torch 2.11.0+cu128`, `cuda:0`). Prefer GPU PyTorch tensors (`torch.fft.fft`, batched matmul, evolutionary/gradient search) for large parallel numerical scoring; keep branch-heavy SAT/Z3/ILP search on CPU.
- **Process Hygiene**: Always set `OPENBLAS_NUM_THREADS=1` before importing `numpy`, print with `flush=True`, enforce hard per-script timeouts (`<= 60s` unless explicitly instructed), and never leave unguarded Windows `multiprocessing` pools hanging.
- **Storage**: Keep all files inside the project directory on `D:\AutoMath\...`; never write project/cache files to `C:`.
