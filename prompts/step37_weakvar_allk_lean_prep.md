# Step 37: Pure-Python Staging & Exact Data Codegen for `AutoMath/WeakVarSmallBand` & `AutoMath/WeakVarAllK` (General `k >= 2` Disproofs)

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\recht_re4`.
- **PARALLEL SAFETY (CRITICAL)**: Sibling worker `step36` is the SOLE owner of `lake build` and `AutoMath/` right now (building `AutoMath/WeakVarK2Pos`).
  - You own ONLY `src/s37_*`, `workspace/s37_*`, `workspace/step37_*`.
  - **DO NOT run `lake` or touch any files inside `AutoMath/`!** Stage all Lean 4 draft modules cleanly inside `workspace/s37_weakvar_allk_staging/AutoMath/WeakVarSmallBand/` and `workspace/s37_weakvar_allk_staging/AutoMath/WeakVarAllK/`.

## Verified Mathematical Source (100% Refereed & Locally Exact-Verified!)
Read `workspace/duet_chanC_thmAB_referee.md` and `src/s36_duet_chanC_verify.py` (which ALREADY passed locally in < 10s: `TAIL_OK`, `PAIRS_OK: 2925 True`, `DESA_OK: 51_rows=True 96_rows=True`, `CHAIN_OK: k=2..50=True`!).

We want to formalize BOTH upgraded general-`k` disproof theorems into Lean 4 right after Step 36 frees `lake build`:
1. **`AutoMath/WeakVarSmallBand`** (Theorem B' — De Sa simplex family):
   - `∀ k n d : ℕ, 7 ≤ k → k ≤ n → n ≤ 2 * k - 7 → n ≤ d → ¬ WeakVarHolds n k d`
   - AND the stronger second band: `∀ k n d : ℕ, 33 ≤ n → k ≤ n → 5 * n ≤ 12 * k - 110 → n ≤ d → ¬ WeakVarHolds n k d`
   - AND the 96 crossing rows `n = 125..220` covering `61 <= k <= 94, k <= n <= nu(k) = (22*k - 84)/9`!
   - Proof architecture: exact De Sa matrices `A_j = (I - u u^T - z_j z_j^T) + (1/sqrt(2))(u + z_j)(u + z_j)^T` (`E_wr = I`), exact polynomial invariant `N_k - 1 = (rho/D)(q(1,0) - q(alpha_k, C_k))`, monotonicity `t <= 1/5` (`n >= 23`) + direct check (`7 <= n <= 22`), analytic convex `Psi(rho)` proof with exact rational Taylor endpoints (`n >= 58` and `n >= 33`), plus `51 + 96 = 147` exact `Z[sqrt(2)]` integer rows!
2. **`AutoMath/WeakVarAllK`** (Lemma 1 + Theorem A1 [3x3 two-sign family, `d >= 3`] + Theorem A2 [tuned hop chain, `2 <= k <= 50`]):
   - **Corollary 1**: `∀ k n d : ℕ, 61 ≤ k → k ≤ n → n ≤ d → ¬ WeakVarHolds n k d` (and `3 ≤ d` once `n > nu(k)` / `n > (12/5)k - 22`!)
   - **Corollary 2**: `∀ k n d : ℕ, 2 ≤ k → 2 ^ (31 * k) ≤ n → 2 ^ (31 * k) ≤ d → ¬ WeakVarHolds n k d`!
   - Proof architecture:
     - **Lemma 1** (`Lemma1.lean`): exact second-order `eps -> 0` polynomial criterion (`p(t) = <phi, (E_wo - E_wr) phi>`, `p(0) = 0`, `p'(0) = 2F/(n(n-1)) > 0`, `||Phi_V^k(I)|| < 1` => `¬ WeakVarHolds n k d`).
     - **Theorem A1** (`TwoSign.lean` + `A1Data.lean`): Lemma 2 (sign-urn run-counting bijection), Lemma 3 (`A_r` cubic bound), Section 2.3 norm bound `(N)`, `k >= 95` explicit positive-coefficient degree-4 polynomial `P(j)`, `51 <= k <= 94` exact rational tails `N(k)` + `542` finite pairs for `k >= 61` (and `2,383` pairs for `51 <= k <= 60` — check if `decide +kernel` in pure `Int` verifies the `542` pairs fast, and whether for Corollary 2 we can even check `51 <= k <= 60` cleanly via `A2` OR via `A1`!).
       **SMART INSIGHT TO CHECK FIRST**: Wait — for `51 <= k <= 60`, Corollary 2 only needs `n >= 2^(31k) >> N(k)`! So Corollary 2 does **NOT** need ANY of the `2,383` finite pairs for `51 <= k <= 60`!! The tail `(★★)` at `N(k)` ALREADY covers ALL `n >= N(k)` (which includes ALL `n >= 2^(31k)` since `N(51) = 1285 << 2^(31*51)`!!)!
       THAT ELIMINATES 2,383 FINITE PAIRS COMPLETELY!! We only ever need the **542 pairs for `61 <= k <= 77`** (for Corollary 1), PLUS the 10 single-point tail checks `N(51)..N(60)` for Corollary 2!!
     - **Theorem A2** (`HopChain.lean` + `A2Data.lean`): 49 rational `J100` values for `k = 2..50`, exact rational recursion `y^(k) < 1, z_k < 1`, `n_0(k) <= 2^(31k)` (ZERO `sqrt(2)` needed!).

## Tasks
1. **Verify the 2,383-Pair Elimination Shortcut & All Edge Cases in Exact Python (`src/s37_verify_lean_plan.py`)**:
   - Confirm in exact `Fraction`/`int` arithmetic:
     - All `7 <= n <= 22` direct sign checks (`alpha_j <= 0 < C_j` and `N_j > 1` for every `j` from `ceil((n+7)/2)` to `n`) in `Z[sqrt(2)]`,
     - All `51 + 96 = 147` `Z[sqrt(2)]` De Sa rows,
     - Exact Taylor endpoint inequalities for `n >= 58` and `n >= 33` in pure integer arithmetic,
     - The `542` pairs for `61 <= k <= 77` in pure integer/rational arithmetic (`decide +kernel` compatible integer scaling, zero `Rat`!),
     - All `44` single-point tail checks `N(51)..N(94)` (noting `N(k) <= 2^(31k)` for all `k = 51..60`!),
     - All `49` `A2` chain checks `k = 2..50` in pure integer arithmetic!
2. **Generate Complete Staged Lean 4 Module Trees (`src/s37_gen_lean_staging.py`)**:
   - Output clean, modular, Mathlib `v4.36.0`-idiomatic `.lean` files into:
     - `workspace/s37_weakvar_allk_staging/AutoMath/WeakVarSmallBand/` (`Statement.lean`, `DeSaModel.lean`, `Invariant.lean`, `Analytic.lean`, `Rows.lean`, `Solution.lean`)
     - `workspace/s37_weakvar_allk_staging/AutoMath/WeakVarAllK/` (`Statement.lean`, `Lemma1.lean`, `TwoSign.lean`, `A1Pairs.lean`, `HopChain.lean`, `A2Data.lean`, `Solution.lean`)
   - Reuse `AutoMath.WeakVarK2.Statement` (`WeakVarHolds` — check whether `WeakVarK2.Statement.WeakVarHolds` already takes general `k`! If `WeakVarHolds n k d` is already general in `k`, import it directly so ALL weak-variance Lean modules share ONE single canonical definition!).
3. **Report**:
   - Write concise summary to `workspace/step37_report.md` and `workspace/step37_verdict.json` (total staged files, exact `Int` check counts, verification exit 0, and exact build order for Step 38 once `step36` releases `lake build`). Do NOT touch `AutoMath/` or run `lake` or `git commit`.
