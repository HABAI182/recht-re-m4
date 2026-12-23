# Step 34: Zero-Import Independent Hostile Referee of Step 32 (Theorem A All-$k \ge 2$, Theorem B $k \ge 7$, $k = 3..6$ Witnesses & $k = 3$ Certificates)

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\recht_re4`.
- **PARALLEL SAFETY (CRITICAL)**: Two sibling workers are running simultaneously (`step31` `k=2` positive unification, `step33` sole `lake build` owner for `UpperBoundFactor3`).
  - You own ONLY `src/s34_*`, `workspace/s34_*`, `workspace/step34_*`.
  - **DO NOT run `lake` or touch any `.lean` files or `AutoMath/`!**
  - **DO NOT touch** `src/s31_*`, `src/s33_*`, `workspace/s31_*`, `workspace/s33_*`.
  - Cap NumPy/BLAS threads to `4`.

## Role: Brutal Independent Hostile Referee (Separate Session, Zero Trust)
Step 32 (`workspace/step32_report.md` and `src/s32_*.py`) claims FIVE major results for `weak-variance-conj` (`E_wo` vs `E_wr` of $A_{i_k}\cdots A_{i_1} A_{i_1}\cdots A_{i_k}$):
1. **Theorem A**: `weak-variance-conj` fails for **EVERY $k \ge 2$** and ALL $n \ge 2^{3k^2+2k+8}$, $d \ge 2^{3k^2+2k+1} + k$.
2. **Theorem B**: `weak-variance-conj` fails for **EVERY $k \ge 7$** and ALL $n$ with $k \le n \le 2k - 7$, $d \ge n$.
3. **$k = 3$ all-$n$ negative**: fails for ALL $n \ge 12888$, $d \ge 8176$.
4. **Exact rational witnesses** at $k = 3, 4, 5, 6$ (`workspace/s32_witness_k{3,4,5,6}.json`).
5. **$k = 3$ positive**: holds for ALL $3 \le n \le 77$ (`workspace/s32_k3_cert_n*.json`).

Your job is to **TRY TO BREAK EVERY SINGLE CLAIM**, write **zero-import stdlib-only** independent audit scripts (importing NO `src/s32_*.py`), and if you find ANY subtle gap, missing case, rounding/integrality slip, off-diagonal sign-average error, or unproved estimate:
- **Flag it loudly and honestly**, AND
- **If it is cleanly fixable** (e.g., adjusting a constant, tightening an inequality, fixing an integer floor/ceiling edge case, or converting `n = 3..7` float Cholesky to exact rational `LDL^T`), write down the exact repaired proof + verify the repair cleanly so Theorem A & Theorem B become 100% bulletproof and ready for Lean 4 formalization!

## Audit Checklist (Execute ALL 5!)

### Audit 1: Line-by-Line Hostile Audit of Theorem A (ALL $k \ge 2$, ALL $n \ge 2^{3k^2+2k+8}$)
Check EVERY SINGLE STEP of Section 1 of `workspace/step32_report.md` AND cross-check against `src/s32_theorem_all_k.py` (without importing it!):
1. **Matrix counts & integrality**: For EVERY $k \ge 2$ and EVERY $n \ge 2^{3k^2+2k+8}$, how is `m` (copies of each hop sign) chosen as a positive INTEGER, how is `h_i` chosen, and does `2 + 2 * m * (K - 1) + N <= n` ALWAYS hold (including at $k = 2$, where $K = 1, K - 1 = 0$)? Does the rounding of `m` change `f_i = 8 m h_i^2 / n` or `n / (2m) <= 1.01 (K - 1)`?
2. **Block-diagonalization & second-order expansion (Step 1)**:
   - Verify the exact formula for `<phi, (E_wo - E_wr) phi> = 2 eps^2 / (n(n-1)) * F + O(eps^4)` from first principles!
   - Specifically verify ALL coefficients in `F = sum_{r=0}^K [(n-1-r) s0_r - (n-1) s_r] - 2 sum_{r<K} (K-r) m0_r` (check signs, factor of 2, endpoints `r = 0` and `r = K`, probe-in-middle vs probe-at-ends terms, `E_wo` normalization `1/(n)_k` vs `E_wr` normalization `1/n^k` — wait: check carefully whether `1/(n)_k` vs `1/n^k` produces `n^r / (n-2)_r` or something else!!).
   - Independently verify the exact second-order `eps^2` coefficient numerically (and via exact rational polynomial in `eps`) against brute-force dense matrices at $(k, n) = (2, 8), (3, 10), (4, 10)$!
3. **Sign-averaging & `Phi^k(I)|_V` norm bound (Steps 2–4)**:
   - Check carefully! In Note 6 of `step32_report.md`, Step 32 noticed off-diagonal terms `(B_ii B_jj + B_ij^2) Z_ij` when the SAME matrix is used twice in `E_wo` — wait: in `Phi(X) = (1/n) sum_a B_a X B_a`, each `B_a` acts independently at each step of `Phi^k(I)`, so DOES averaging `B_a X B_a` over `+` and `-` signs REALLY keep diagonal matrices diagonal? Check algebraically for `(a v_{i-1} + b v_i)(a v_{i-1} + b v_i)^T` averaged over `b -> -b`!
   - Wait: what about the JUMP matrices `beta (x v_{K-1} + e_r)(x v_{K-1} + e_r)^T`? `e_r` is NOT sign-averaged! So `Phi^j(I)` has off-diagonal entries between `v_{K-1}` and `sum_r e_r`! Verify Step 4's exact matrix structure of `Phi^j(I)` on `span(v_0..v_{K-1}) + R^N` (including the cross-term between `v_{K-1}` and `sum_r e_r / sqrt(N)`!) and verify the exact operator norm bound `||Phi^k(I)|_V|| < 1` for ALL $k \ge 2$!
4. **Lower bound on `F` (Step 5)**:
   - Check EVERY single inequality:
     - `(n-1-r) n^r / (n-2)_r >= n - 1 + (r(r+1)/2)(1 - (r+3)/n)` (wait: does it hold for ALL `r >= 0`, `n >= r + 3`? Check `r = 0, 1, 2`!),
     - Does `s0_r` vs `s_r` have any negative contribution from repeated indices OTHER than `Rep`? Check if a word with a repeated hop index could make `s_r > s0_r` by MORE than `Rep`, AND check whether `Rep` properly bounds `|s_r - s0_r|` (especially when `r >= 2`, `n` is finite, and there are `2` probes whose `B = 0`, so `s_r` averages over ALL `n` indices including probes while `s0_r` averages over `n - 2` distinct non-probe indices!! Check the exact combinatorial weights!).
     - Check the bound on `|m0_r| <= 1.01 (5/32)^(r/2)` — wait: `m0_r = avg <y, B_{a_r}...B_{a_1} y>` over distinct non-probe indices! Since `y = v_0`, `B_a` is PSD, and `m0_r` is NOT a norm-squared, check carefully how Cauchy-Schwarz bounds `|m0_r|` from `s0_r` (and check `r = 0`: `m0_0 = 1`, `r = 1`: `m0_1 = 0` or `> 0`? Wait: for `r = 1`, `B_a = h_1 (2v_0 +- v_1)(2v_0 +- v_1)^T` gives `<v_0, B_a v_0> = 4 h_1^2`, so `m0_1 = 4 * 2m h_1^2 / (n-2) = (n/(n-2)) f_1 / 2`! Wait: check `r = 0`! At `r = 0`, `2(K - 0) m0_0 = 2 K`! Does `3.33 K` cover `2 K` + `r >= 1`? Check exact numbers for `K = 1, 2, 3, ...`!).
   - Write an independent Python script `src/s34_referee_thmA.py` checking EVERY algebraic formula and numerical/exact bound for $k = 2..20$ AND exact symbolic proof verification!

### Audit 2: Hostile Audit of Theorem B (ALL $k \ge 7$, $k \le n \le 2k - 7$, $d \ge n$)
Write `src/s34_referee_thmB.py` (zero imports from `s32_*`):
1. Check `A_j = (I + u z_j^T + z_j u^T)^{1/2}`: verify exact eigenvalues of `I + u z_j^T + z_j u^T` (must be `>= 0` so PSD square root exists!), verify exact formula for `A_j`, verify `E_wr = I` identically!
2. Re-derive the 3-step recurrence `(alpha', C', N')` from scratch and cross-check it against EXPLICIT dense `n x n` matrices (using exact `A_j` matrices, no recurrence shortcut!) at `(k, n) = (3, 4), (4, 5), (7, 7), (8, 8), (8, 9)`!
3. Independently verify the exact quadratic invariant `N_k - 1 = (rho / D) (q(1,0) - q(alpha_k, C_k))` symbolically, verify ALL 2,304 pairs for `7 <= n <= 101` in exact $\mathbb{Q}(\sqrt{2})$ arithmetic, AND verify every single analytic step of the `n >= 102` proof!

### Audit 3: Independent Audit of `k = 3..6` Witnesses, `k = 3` (`n >= 12888`), and `k = 3` (`n = 3..77`)
1. Spot-audit `workspace/s32_witness_k{3,4,5,6}.json` with an independent zero-import check (confirm exact PSD, exact `||E_wr||`, exact `<phi, E_wo phi> > ||E_wr||`, and dense brute-force match at small `(k, n)`).
2. Audit `src/s32_k3_all_n.py` (`k = 3, n >= 12888`).
3. Audit `workspace/s32_k3_cert_n*.json` (`n = 3..77`): check with a zero-import checker on a representative spread (including `n = 3, 4, 5, 6, 7, 8, 20, 50, 76, 77`) + dense random PSD matrix substitution check at `n = 3, 7, 77`! AND for `n = 3..7` (where Step 32 used floating Cholesky), check whether exact rational `LDL^T` works directly (or verify rigorous certified Gershgorin/Cholesky error bound!).

## Deliverables
1. `src/s34_referee_thmA.py`, `src/s34_referee_thmB.py`, `src/s34_referee_k3_and_witnesses.py` (all executed!)
2. Detailed, sober, uncompromising referee report **`workspace/step34_referee_report.md`** and **`workspace/step34_verdict.json`** giving per-claim verdicts (`PASS` / `PASS_WITH_REPAIR` / `FAIL`) and exact repaired proofs/constants for any slip found! Do NOT touch `AutoMath/` or `git commit`/`git push`.
