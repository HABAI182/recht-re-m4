# Step 39: Complete, Build & Full-Audit `AutoMath/WeakVarAllK` (FINAL Recht–Ré Lean 4 Target — Corollaries 1 & 2!)

## Context & Ownership Rules
- Workspace: `D:\AutoMath\recht_re4`.
- You are the **SOLE owner** of `lake build`, `AutoMath/WeakVarAllK/`, `src/s39_*`, `workspace/s39_*`, `workspace/step39_*`.
- **DO NOT touch** any of the 13 frozen Lean modules (`RechtRe4`, `RechtRe5`, `RechtRe5Upper`, `RechtReL7Core`, `RechtRe6`, `RechtRe7`, `RechtReP0Core`, `RechtRe8`, `UpperBoundFactor3`, `WeakVar77`, `WeakVarK2`, `WeakVarK2Sharp`, `WeakVarK2Pos`, `WeakVarSmallBand`).
- Update `AutoMath.lean` ONLY AFTER `audit_lean.py --mode full --strict-lint` passes!

## Existing Verified Assets (Reuse Directly — Do NOT Redo!)
1. **FIVE core `WeakVarAllK` modules ALREADY WRITTEN by Step 37** in `workspace/s37_weakvar_allk_staging/AutoMath/WeakVarAllK/`:
   - `PermAvg.lean` (11.0 KB)
   - `Probe.lean` (16.7 KB)
   - `Lemma1.lean` (17.2 KB)
   - `Urn.lean` (15.4 KB)
   - `TwoSign.lean` (22.8 KB)
   Promote these 5 files into `AutoMath/WeakVarAllK/` and inspect them first!
2. **`AutoMath/WeakVarSmallBand` is ALREADY compiled & audited!**
   Import `AutoMath.WeakVarSmallBand.Solution` directly for:
   - `not_holds_half` (`k ≥ 7, n + 7 ≤ 2*k, n ≤ d`)
   - `not_holds_slope` (`33 ≤ n, 5*n + 110 ≤ 12*k, n ≤ d`)
   - `not_holds_middle` (`61 ≤ k ≤ 94, 9*n + 84 ≤ 22*k, n ≤ d`)
3. **100% Exact Reference Proof & Python Verifier**:
   - `workspace/duet_chanC_thmAB_referee.md`
   - `src/s36_duet_chanC_verify.py` (passed locally: `TAIL_OK`, `PAIRS_OK: 2925 True`, `DESA_OK`, `CHAIN_OK: k=2..50=True`).
   - Remember the 2,383-pair shortcut: for `51 <= k <= 60`, Corollary 2 only needs `n >= 2^(31k) >> N(k)`, so you ONLY need the `542` finite pairs (`61 <= k <= 77`) for Corollary 1, plus the single-point tail checks `N(51)..N(94)` (or `N(51)..N(77)`) and `k >= 95` positive degree-4 polynomial `P(j)`!

## Target Theorem (`AutoMath/WeakVarAllK/Statement.lean`)
Import `AutoMath.WeakVarK2.Statement` (`WeakVarHolds`). Prove ALL of the following in `TargetProp`:
```lean
def TargetProp : Prop :=
  (∀ k n d : ℕ, 61 ≤ k → k ≤ n → n ≤ d → ¬ WeakVarHolds n k d) ∧
    (∀ k n d : ℕ, 95 ≤ k → 12 * k < 5 * n + 110 → 3 ≤ d → ¬ WeakVarHolds n k d) ∧
    (∀ k n d : ℕ, 61 ≤ k → k ≤ 94 → 22 * k < 9 * n + 84 → 3 ≤ d → ¬ WeakVarHolds n k d) ∧
    (∀ k n d : ℕ, 2 ≤ k → 2 ^ (31 * k) ≤ n → 2 ^ (31 * k) ≤ d → ¬ WeakVarHolds n k d)
```
(Check `95 <= k` boundary `12*k < 5*n + 110` vs `5*n + 110 <= 12*k` from `WeakVarSmallBand.not_holds_slope` so they partition `n >= k` with ZERO gap! Similarly `22*k < 9*n + 84` complements `9*n + 84 <= 22*k` from `WeakVarSmallBand.not_holds_middle` with ZERO gap! Include `hypotheses_nonvacuous` matching `WeakVarSmallBand/Statement.lean`!)

## Engineering Rules
- Use `decide +kernel` on pure `Int` / `Nat` for the 542 pairs (`61 <= k <= 77`), the tail checks `N(51)..N(77)`, and the 49 chain checks `k = 2..50` (ZERO `Rat`, ZERO `native_decide`, ZERO `sorry`, ZERO warnings, ZERO `sqrt(2)` in `HopChain.lean`!).
- Build with `LEAN_NUM_THREADS=8`, `$env:AUTOMATH_LEAN_MEMORY_MB='4096'`.

## Verification & Audit Requirements
1. Build `lake build AutoMath.WeakVarAllK.Solution`.
2. Save SHA256 of `AutoMath/WeakVarAllK/Statement.lean` to `workspace/s39_weakvarallk_sha256.txt`.
3. Run `D:\python\python.exe scripts\audit_lean.py --mode full --lean-root D:\AutoMath\recht_re4 --mod-name WeakVarAllK --stmt-hash <SHA> --strict-lint --out-json workspace/s39_weakvarallk_audit.json`.
4. Check module import hygiene & separate kernel replay across all `AutoMath/WeakVarAllK/*.lean` modules.
5. After full audit passes, add `AutoMath.WeakVarAllK.Statement` and `AutoMath.WeakVarAllK.Solution` to `AutoMath.lean` and run `lake build AutoMath` (0 warnings).
6. Write concise factual report to `workspace/step39_report.md` and `workspace/step39_verdict.json`. Do NOT `git commit` or `git push`.
