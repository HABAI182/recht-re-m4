# Step 30: Complete, Build & Full-Audit `AutoMath/RechtRe8` (`m = 8` Exact Thresholds)

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\recht_re4`.
- **PARALLEL SAFETY (CRITICAL)**: Two sibling workers (`step31`, `step32`) are running pure-Python jobs simultaneously.
  - You are the **SOLE owner** of `lake build`, `AutoMath/RechtReP0Core/`, `AutoMath/RechtRe8/`, `src/s30_*`, `workspace/s30_*`, `workspace/step30_*`.
  - **DO NOT touch** any of the 9 frozen Lean modules (`RechtRe4`, `RechtRe5`, `RechtRe5Upper`, `RechtReL7Core`, `RechtRe6`, `RechtRe7`, `WeakVar77`, `WeakVarK2`, `WeakVarK2Sharp`).
  - **DO NOT touch** `src/s31_*`, `src/s32_*`, `workspace/s31_*`, `workspace/s32_*`.
  - Leave `AutoMath.lean` untouched until `audit_lean.py --mode full` passes (then you may add `RechtReP0Core` and `RechtRe8` imports or let the orchestrator add them).

## Existing Assets Already Verified (DO NOT Redo!)
Step 28 ALREADY completed and verified the entire `m = 8` pure-`Int` export (**44 / 44 PASS** in `workspace/s28_m8_verify.json`):
- `workspace/s28_m8_int_L.json`, `workspace/s28_m8_int_U.json`, `workspace/s28_m8_int_witnesses.json`
- `src/s28_m8_gen_lean.py`, `src/s28_lean_src/`
- `workspace/s28_m8_lean_staging/AutoMath/RechtReP0Core/` (4 files: `Defs.lean`, `Patterns.lean`, `Perm.lean`, `Weights.lean`)
- `workspace/s28_m8_lean_staging/AutoMath/RechtRe8/` (414 files, including `LCert.lean`, `UCert.lean`, all `L*` and `U*` SDD/Star/Words/Kernel modules!)

## Mission
1. **Inspect `workspace/s28_m8_lean_staging/` & `AutoMath/RechtRe7/`** (`Statement.lean`, `Solution.lean`, `Witnesses.lean`, and `AutoMath/RechtReL7Core/L7Bridge.lean` / `SDD.lean`).
2. **Promote & Complete `AutoMath/RechtReP0Core/` and `AutoMath/RechtRe8/`**:
   - Copy/promote the staged modules from `workspace/s28_m8_lean_staging/AutoMath/` into `AutoMath/RechtReP0Core/` and `AutoMath/RechtRe8/` (fixing any minor API/import/bridge details needed to compile cleanly against Lean `v4.36.0` / Mathlib `v4.36.0` and `AutoMath/RechtReL7Core/SDD.lean`).
   - Author **`AutoMath/RechtRe8/Statement.lean`** matching the EXACT Mathlib `Matrix.Norms.L2Operator` interface and style of `AutoMath/RechtRe6/Statement.lean` and `AutoMath/RechtRe7/Statement.lean`:
     - Exact lower threshold: `n_0^-(8) = 14` (holds all `n >= 14, d >= 1`; fails `n = 8..13` for all `d >= n` via pure-`Int` PSD witnesses from `workspace/s28_m8_int_witnesses.json`),
     - Exact upper threshold: `n_0^+(8) = 11` (holds all `n >= 11, d >= 1`; fails `n = 8, 9, 10` for all `d >= d_0(n)` — specifically `d >= 36, 45, 55` from `s28_m8_int_witnesses.json`),
     - Exact two-sided threshold: `n_0(8) = 14` (both lower and upper hold iff `n >= 14`),
     - Include `hypotheses_nonvacuous` matching `RechtRe7/Statement.lean`.
   - Author **`AutoMath/RechtRe8/Witnesses.lean`** (all 9 pure-`Int` counterexamples, zero `Rat`, zero `native_decide`) and **`AutoMath/RechtRe8/Solution.lean`** tying together `LCert`, `UCert`, `RechtReP0Core` bridge, and `Witnesses`!
3. **Compile & Full Zero-Trust Audit**:
   - Build with `$env:AUTOMATH_LEAN_MEMORY_MB='4096'; lake build AutoMath.RechtRe8.Solution` (parallel jobs are fine; keep memory per job safe).
   - Save SHA256 of `AutoMath/RechtRe8/Statement.lean` to `workspace/s30_rechtre8_sha256.txt`.
   - Run `D:\python\python.exe scripts\audit_lean.py --mode full --lean-root D:\AutoMath\recht_re4 --mod-name RechtRe8 --stmt-hash <SHA> --strict-lint --out-json workspace/s30_rechtre8_audit.json`.
   - Verify: `passed: true`, 0 `sorry`, 0 warnings, ONLY `{Classical.choice, Quot.sound, propext}`, ZERO `native_decide`, ZERO `public import` hygiene issues.
4. **Report**:
   - Write concise factual summary to `workspace/step30_report.md` and `workspace/step30_verdict.json`. Do NOT `git commit` or `git push`.
