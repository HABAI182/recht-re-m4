# Project `recht_re4` — Step 5B: Independent Hostile Referee Review (Round 1) for $m = 5$ Exact Threshold ($n \ge 6$ True & $n = 5$ False)

You are a **ruthless, independent Annals/JAMS referee** (fresh session) auditing the claimed exact threshold proof for the **$m = 5$ Recht–Ré first inequality (`bias-conj`)**:
- **(Positive side)**: Holds for **ALL $n \ge 6$**, ALL $d \ge 1$, all complex Hermitian PSD matrices $A_1, \dots, A_n \succeq 0$.
- **(Negative side)**: **FAILS at $n = 5$** via five explicit rank-one $2 \times 2$ Gaussian-integer PSD matrices summing to $46 I$.

Read ONLY:
1. `CLAUDE.md`
2. `workspace/m5_blueprint.md`
3. `workspace/m5_certificate_exact.json`
4. `workspace/m5_ldlt_exact.json` (if present)

**DO NOT run, import, or trust ANY `src/m5_*.py` script!** Write your own completely independent zero-trust verifier `src/m5_referee_r1_verify.py` (`<= 90s`, `OPENBLAS_NUM_THREADS=1`, `flush=True`, log in `workspace/logs/m5_referee_r1_verify.log`).

## Adversarial Audit Checklist (All 5 Checks Mandatory!)
1. **Verify the Exact $n = 5$ Counterexample From Scratch**:
   - Read the five $2 \times 2$ Gaussian-integer rank-one matrices $A_1, \dots, A_5$ directly from `workspace/m5_blueprint.md` (or `m5_certificate_exact.json`).
   - Verify in **exact Gaussian-integer / `sympy` arithmetic**:
     - Each $A_i = v_i v_i^*$ is Hermitian PSD ($v_i \in \mathbb{Z}[i]^2$).
     - $\sum_{i=1}^5 A_i = 46 I_2$ (exact!).
     - Compute $S_5(A_1, \dots, A_5) = \sum_{\text{120 permutations}} A_{\sigma(1)} A_{\sigma(2)} A_{\sigma(3)} A_{\sigma(4)} A_{\sigma(5)}$ **by literal sum over all 120 permutations**!
     - Verify $S_5$ is Hermitian and compute its exact eigenvalues (and exact operator norm $\|S_5\|_{\mathrm{op}}$), confirming strictly
       $$\left\|\frac{1}{120} S_5(A)\right\|_{\mathrm{op}} > \left\|\left(\frac{1}{5} \sum_{i=1}^5 A_i\right)^5\right\|_{\mathrm{op}} = \left(\frac{46}{5}\right)^5!$$
     - Verify the exact violation ratio (and confirm zero floating point is needed to prove the strict inequality!).
2. **Verify the $m = 5$, All-$n \ge 6$ Noncommutative Identity From Scratch**:
   - Check EVERY normalization factor, denominator (no pole for real $n \ge 6$!), and edge case at $n = 6$ (note: for $k \ge 1$, $N_k = n - 1 = 5 \ge 4$, so `sym2` is non-empty even at $n = 6$!).
   - Expand the RHS literally in the **free $*$-algebra** $\mathbb{Q}\langle A_1, \dots, A_n \rangle$ (substituting $A_0 = 1 - \sum_{i=1}^n A_i$, `Fraction` arithmetic, NO orbit-counting shortcuts) for **$n = 6, 7$** (and $n = 8$ if within 60s), verifying **EXACT equality** with $c_{5, n} \cdot 1 - \varepsilon S_5(A_1, \dots, A_n)$ for BOTH $\varepsilon = +1$ (U5) and $\varepsilon = -1$ (L5), where $c_{5, n} = \frac{n(n-1)(n-2)(n-3)(n-4)}{n^5} = \frac{(n-1)(n-2)(n-3)(n-4)}{n^4}$!
   - Independently derive the **symbolic-in-$n$ identity across ALL 76 word patterns of length $\le 5$** AND cross-check via degree-bounded integer interpolation!
   - Include negative controls (perturbed entry, flipped sign, missing adjoint) confirming your verifier catches errors!
3. **Exact Symbolic $LDL^T$ Positivity for ALL Real $n \ge 6$**:
   - For ALL 12 Gram blocks across U5 and L5:
     - Compute (or independently verify from `workspace/m5_ldlt_exact.json`) an **exact symbolic rational $P L D L^T P^T = G(n)$** decomposition over $\mathbb{Q}(n)$!
     - Verify every denominator in $L(n)$ and $D(n)$ is strictly positive for ALL $n \ge 6$ (nonnegative coefficients in $s = n - 6$, positive constant term).
     - Verify every pivot $d_r(n)$ is $\ge 0$ for ALL real $n \ge 6$ (check whether ALL pivots have purely nonnegative coefficients in $s = n - 6$, or give explicit SOS certificate for any mixed-sign pivot!).
     - Export clean verified factors to `workspace/m5_ldlt_exact.json` (ready for Lean 4!).
4. **Operator-Norm Scaling & Complex Hermitian Check**:
   - Verify the reduction from $-c_{5, n} I \preceq S_5(\tilde A) \preceq c_{5, n} I$ ($\tilde A_i \succeq 0, \sum \tilde A_i \preceq I$) to $\|(\frac{1}{n^{\underline{5}}}) S_5(A)\|_{\mathrm{op}} \le \|(\frac{1}{n} \sum A_i)^5\|_{\mathrm{op}}$, including:
     - $S_5$ is Hermitian (reversing 5-tuples is a bijection!),
     - $\|P^5\|_{\mathrm{op}} = \|P\|_{\mathrm{op}}^5$ for Hermitian $P \succeq 0$ (note: for Lean 4, $5$ is NOT a power of $2$, so note the cleanest Mathlib proof of `‖P ^ 5‖ = ‖P‖ ^ 5` for `IsSelfAdjoint P` — e.g. `IsSelfAdjoint.norm_pow` or spectral radius!),
     - $P = 0 \implies A_i = 0 \implies S_5 = 0$,
     - Valid for all complex Hermitian PSD $d \times d$ matrices ($d \ge 1$) and any unital $C^*$-algebra!
   - Run 100+ randomized complex Hermitian matrix checks across $n \in \{6, 7, 8, 10, 12\}$, $d \in \{1, 2, 3, 5\}$ verifying identity error `< 1e-13` and every $LDL^T$ summand PSD (`min_eig > -1e-13`)!
5. **Lean 4 Reuse Assessment**:
   - Check how directly `AutoMath/RechtRe4/{Certificate,SumIdentities,Blocks}.lean` can be reused/generalized for `AutoMath/RechtRe5/` (and estimate exact pivot polynomial degrees in `m5_ldlt_exact.json`!).

## Required Deliverables
- `src/m5_referee_r1_verify.py` (log in `workspace/logs/m5_referee_r1_verify.log`).
- `workspace/m5_ldlt_exact.json` (verified exact symbolic $LDL^T$ factors in $s = n - 6$).
- `workspace/m5_referee_r1_report.md`.
- `workspace/m5_referee_r1_verdict.json`:
  ```json
  {
    "round": 1,
    "verdict": "PASS | FAIL",
    "n5_counterexample_exact_verified": true,
    "free_algebra_exact_n6_n7": true,
    "symbolic_all_n_ge_6_verified": true,
    "exact_ldlt_psd_all_n_ge_6": true,
    "operator_norm_reduction_airtight": true,
    "blocking_issues": [],
    "minor_notes": [],
    "summary": "..."
  }
  ```
