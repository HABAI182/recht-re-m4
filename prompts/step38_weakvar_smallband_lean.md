# Step 38: Build & Full-Audit `AutoMath/WeakVarSmallBand` (Theorem B' — De Sa Simplex Band & 147 Exact `Z[sqrt(2)]` Rows)

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\recht_re4`.
- **PARALLEL SAFETY (CRITICAL)**: Sibling worker `step37` is finishing staging `WeakVarAllK` inside `workspace/s37_weakvar_allk_staging/AutoMath/WeakVarAllK/`.
  - You are the **SOLE owner** of `lake build`, `AutoMath/WeakVarSmallBand/`, `src/s38_*`, `workspace/s38_*`, `workspace/step38_*`.
  - **DO NOT touch** `workspace/s37_*` (read-only copy from `workspace/s37_weakvar_allk_staging/AutoMath/WeakVarSmallBand/` only!), `src/s37_*`, or `AutoMath/WeakVarAllK/`.
  - **DO NOT touch** any of the 12 frozen Lean modules (`RechtRe4`, `RechtRe5`, `RechtRe5Upper`, `RechtReL7Core`, `RechtRe6`, `RechtRe7`, `RechtReP0Core`, `RechtRe8`, `UpperBoundFactor3`, `WeakVar77`, `WeakVarK2`, `WeakVarK2Sharp`, `WeakVarK2Pos`).
  - Update `AutoMath.lean` ONLY AFTER `audit_lean.py --mode full --strict-lint` passes!

## Existing Staged Draft (Already Written by Step 37!)
Copy all 7 files from `workspace/s37_weakvar_allk_staging/AutoMath/WeakVarSmallBand/` into `AutoMath/WeakVarSmallBand/`:
- `Statement.lean`
- `DeSaModel.lean`
- `Words.lean`
- `Invariant.lean`
- `Analytic.lean`
- `Rows.lean`
- `Solution.lean`

Reference math (100% refereed & locally exact-verified in `workspace/duet_chanC_thmAB_referee.md` and `src/s36_duet_chanC_verify.py`):
- Proves for `WeakVarHolds` (imported from `AutoMath.WeakVarK2.Statement`):
  1. `∀ k n d : ℕ, 7 ≤ k → k ≤ n → n ≤ 2 * k - 7 → n ≤ d → ¬ WeakVarHolds n k d`
  2. `∀ k n d : ℕ, 33 ≤ n → k ≤ n → 5 * n ≤ 12 * k - 110 → n ≤ d → ¬ WeakVarHolds n k d`
  3. Crossing band needed by `WeakVarAllK` Corollary 1: `∀ k n d : ℕ, 61 ≤ k → k ≤ 94 → k ≤ n → n ≤ (22 * k - 84) / 9 → n ≤ d → ¬ WeakVarHolds n k d` (via the 96 exact `Z[sqrt(2)]` rows `n = 125..220` + monotonicity in `k`)!
- Include `hypotheses_nonvacuous` in `Statement.lean` matching `WeakVarK2Sharp/Statement.lean` and `WeakVarK2Pos/Statement.lean`!

## Mission
1. Promote the 7 staged files into `AutoMath/WeakVarSmallBand/`, inspect `Statement.lean` carefully to make sure it exposes all 3 bands cleanly (including the crossing theorem for `WeakVarAllK` to import!) and `hypotheses_nonvacuous`.
2. Fix any Lean `v4.36.0` / Mathlib `v4.36.0` compile issues cleanly — ZERO `sorry`, ZERO `native_decide`, ZERO `axiom`, ZERO warnings, minimal clean imports (`LEAN_NUM_THREADS=8`, `$env:AUTOMATH_LEAN_MEMORY_MB='4096'`).
3. Compile `lake build AutoMath.WeakVarSmallBand.Solution`.
4. Save SHA256 of `AutoMath/WeakVarSmallBand/Statement.lean` to `workspace/s38_weakvarsmallband_sha256.txt`.
5. Run `D:\python\python.exe scripts\audit_lean.py --mode full --lean-root D:\AutoMath\recht_re4 --mod-name WeakVarSmallBand --stmt-hash <SHA> --strict-lint --out-json workspace/s38_weakvarsmallband_audit.json`.
6. Check module import hygiene & separate kernel replay across all `AutoMath/WeakVarSmallBand/*.lean` modules.
7. After full audit passes, add `AutoMath.WeakVarSmallBand.Statement` and `AutoMath.WeakVarSmallBand.Solution` to `AutoMath.lean` and run `lake build AutoMath` (0 warnings).
8. Write concise factual report to `workspace/step38_report.md` and `workspace/step38_verdict.json`. Do NOT `git commit` or `git push`.
