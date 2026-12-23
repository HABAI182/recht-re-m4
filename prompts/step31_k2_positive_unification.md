# Step 31: Finish Unifying `k = 2` Positive Proof (`n = 3..38`) & Stage `AutoMath/WeakVarK2Pos` Lean 4 Codegen

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\recht_re4`.
- **PARALLEL SAFETY (CRITICAL)**: Sibling workers are running simultaneously (`step30` owns `lake build` for `RechtRe8`, `step32` runs general-$k$ research).
  - You own ONLY `src/s31_*`, `workspace/s31_*`, `workspace/step31_*`.
  - **DO NOT run `lake` or touch any `.lean` files inside `AutoMath/`!** Stage any Lean 4 drafts cleanly inside `workspace/s31_k2_pos_lean_staging/`.
  - Cap BLAS/NumPy/CVXPY/Clarabel threads to `6` (`OMP_NUM_THREADS=6`, `OPENBLAS_NUM_THREADS=6`, `MKL_NUM_THREADS=6`).

## Existing Assets (Read First — Do NOT Redo!)
1. **Sharp Lemma K is ALREADY formalized and audited in Lean 4!**
   - See `AutoMath/WeakVarK2Sharp/LemmaK.lean`:
     - `lemmaK`: `‖∑ i, A i * A i‖ ^ 2 ≤ (√n + 1) / 2 * ‖∑ j, A j * (∑ i, A i * A i) * A j‖`
     - `lemmaK_cut`: if `‖T‖ ≤ μ ^ 2`, `1 ≤ 2 c ^ 2`, `n ≤ (2 c ^ 2 - 1) ^ 2`, then `‖P‖ ≤ c * μ`.
   - This means ANY positive certificate for `k = 2` that uses the Lemma K cut `P <= c * n * I` (when `T <= n^2 I`) is now **100% formalizable in Lean 4 with ZERO hand-proved assumptions**!
2. **Step 27's prior exploration scripts are on disk** in `src/s27_*.py` (`s27_ccrit.py`, `s27_cuts.py`, `s27_cutscan.py`, `s27_face.py`, `s27_fit.py`, `s27_l4.py`, `s27_moe.py`, `s27_prune.py`, `s27_scan.py`, `s27_sdp.py`, `s27_uniform.py`, etc.). Inspect what Step 27 already found before writing new code!

## Mission
1. **Determine the Cleanest, Fewest-Regime Exact Proof for ALL `n = 3..38`**:
   - Note that `n = 2` is trivial (already proved in `WeakVar` / elementary 2-matrix algebra — include a clean 5-line proof for `n = 2` in the Lean plan so `2 <= n <= 38` has ZERO gap!).
   - For `n = 3..38`: use Step 27's discoveries to build the **minimal-regime uniform-in-$n$ exact rational / pure-`Int` dyadic SDD certificates** covering every integer `3 <= n <= 38` (ideally 1 or 2 polynomial-in-$n$ regimes, or the smallest feasible split — e.g. `3..28` Level-3 uniform + `29..38` Level-4+Lemma K uniform, OR a single uniform Level-4+Lemma K certificate for all `3..38`, OR whatever exact split gives the cleanest compact `Int` SDD certificate!).
   - IMPORTANT: Optimize for **elegance AND Lean 4 fast kernel verification** (pure `Int` lower-triangular dyadic SDD matching `AutoMath/RechtReL7Core/SDD.lean`, small bit-widths, zero `Rat`, zero `native_decide`).
2. **Zero-Import Exact Verification (`src/s31_k2_pos_verify.py`)**:
   - Write a standalone stdlib-only verifier checking EVERY integer `n` in `3..38` (or exact polynomial/Bernstein identities + exact `Int` SDD positivity across the whole range), plus dense random PSD matrix substitution checks at `n = 3, 10, 28, 38`, plus negative controls (reject `n = 39`, reject perturbed entries).
   - Must exit 0 with zero residual on ALL word patterns!
3. **Stage Lean 4 Codegen (`src/s31_k2_pos_gen_lean.py` -> `workspace/s31_k2_pos_lean_staging/`)**:
   - Draft the complete Lean 4 module tree for **`AutoMath/WeakVarK2Pos/`** (`Statement.lean` proving `∀ n d, 2 ≤ n → n ≤ 38 → 1 ≤ d → WeakVarHolds n 2 d`, `Solution.lean`, `Core.lean`, and all `Int`-SDD certificate modules importing `AutoMath.WeakVarK2Sharp.LemmaK` and `AutoMath.RechtReL7Core.SDD`), written ONLY into `workspace/s31_k2_pos_lean_staging/` (do NOT touch `AutoMath/` or run `lake`!).
   - Once `AutoMath/WeakVarK2Pos` builds in the next cycle, combining it with `AutoMath/WeakVarK2Sharp` will yield a **100% Lean 4 verified complete if-and-only-if classification of `weak-variance-conj` at $k = 2$**!

## Deliverables
1. `src/s31_*.py` + `src/s31_k2_pos_verify.py` (executed, exit 0)
2. Unified exact pure-`Int` certificate JSON(s) in `workspace/s31_k2_pos_*.json`
3. Staged Lean 4 modules in `workspace/s31_k2_pos_lean_staging/`
4. Concise factual report `workspace/step31_report.md` and `workspace/step31_verdict.json`. Do NOT touch `AutoMath/` or run `git commit`/`git push`.
