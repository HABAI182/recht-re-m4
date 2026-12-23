# Step 31b: Finish Step 31 (`k = 2` Positive Unification Rounding, Zero-Import Verifier & `WeakVarK2Pos` Lean Staging)

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\recht_re4`.
- Step 31 hit `MAX_TURNS` right while running `src/s31_k2_pos_round.py`!
- **PARALLEL SAFETY (CRITICAL)**: Two sibling workers (`step33` sole `lake build` owner for `UpperBoundFactor3`, `step34` hostile referee of Step 32) are running simultaneously.
  - You own ONLY `src/s31_*`, `workspace/s31_*`, `workspace/step31_*`.
  - **DO NOT run `lake` or touch any `.lean` files inside `AutoMath/`!** Stage any generated Lean files ONLY in `workspace/s31_k2_pos_lean_staging/`.
  - Cap BLAS/NumPy threads to `6`.

## Immediate Continuation Tasks
1. **Inspect existing Step 31 progress first (do NOT redo prior solves!)**:
   - Read `src/s31_k2_pos_round.py`, `src/s31_k2_pos_gen.py`, `src/s31_k2_pos_cert.py`, `src/s31_k2_pos_model.py`, and list `workspace/s31_scratch/` to see the exact unified regime decomposition & solver outputs already achieved!
2. **Finish Exact Pure-`Int` Dyadic SDD Rounding & Save Final Certificates**:
   - Complete `src/s31_k2_pos_round.py` (or clean successor `src/s31_k2_pos_finalize.py`) so EVERY regime covering `3 <= n <= 38` is saved as exact pure-`Int` / dyadic-`Int` SDD JSON(s) in `workspace/s31_k2_pos_*.json` with **ZERO residual** on all word patterns!
3. **Standalone Zero-Import Exact Verifier (`src/s31_k2_pos_verify.py`, exit 0)**:
   - Stdlib only (plus optional `numpy` ONLY for independent dense random PSD matrix substitution checks at `n = 3, 10, 28, 38`).
   - Verify EVERY integer `n` in `3..38` (or exact polynomial/Bernstein positivity across every regime), exact `Int` SDD / `LDL^T`, exact Lemma K cut direction (`(2 c^2 - 1)^2 >= n`), AND negative controls (reject `n = 39`, reject perturbed entries).
4. **Stage Clean Lean 4 Codegen (`src/s31_k2_pos_gen_lean.py` -> `workspace/s31_k2_pos_lean_staging/`)**:
   - Generate the Lean 4 module tree for **`AutoMath/WeakVarK2Pos/`** (`Statement.lean` proving `∀ n d, 2 ≤ n → n ≤ 38 → 1 ≤ d → WeakVarHolds n 2 d`, importing `AutoMath.WeakVarK2.Statement`, `AutoMath.WeakVarK2Sharp.LemmaK`, and `AutoMath.RechtReL7Core.SDD`, plus `n = 2` elementary proof and the unified `3..38` `decide +kernel` certificate modules) cleanly into `workspace/s31_k2_pos_lean_staging/` (do NOT touch `AutoMath/` or run `lake`!).
5. **Report**:
   - Write concise, sober summary to `workspace/step31_report.md` and `workspace/step31_verdict.json` (regime count, exact bit-widths, block sizes, verifier exit code, staging file count). Do NOT `git commit` or `git push`.
