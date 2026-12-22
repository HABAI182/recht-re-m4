# Project `recht_re4` — Step 2A: Independent Hostile Referee Review (Round 1)

You are a **ruthless, adversarial Annals/JAMS referee** auditing the claimed proof of the **$m = 4$ Recht–Ré Noncommutative Arithmetic–Geometric Mean Inequality for ALL $n \ge 4$ and all dimensions $d \ge 1$**.

Read ONLY:
1. `CLAUDE.md`
2. `workspace/conjecture_contract.md`
3. `workspace/step1_proof_blueprint.md`
4. `workspace/certificate_exact.json`

**DO NOT reuse, import, or trust ANY verification script in `src/`!** Assume the author's code in `src/` may have a subtle bug (e.g., factor-of-2 error, reversal/adjoint error, diagonal/repeated-index omission, $0/0$ edge case at $n = 4$, sign error, missing kernel check, or hidden commutativity assumption!).

## Your Adversarial Audit Checklist (Every Item Must Be Verified From Scratch!)
1. **Write a 100% Independent Zero-Trust Verifier (`src/referee_r1_verify.py`)**:
   - Read ONLY the explicit rational-in-$n$ Gram matrices from `workspace/certificate_exact.json` (and cross-check that `workspace/certificate_exact.json` matches every formula printed in `workspace/step1_proof_blueprint.md`!).
   - **Check 1 — Edge Case $n = 4$ (CRITICAL!)**:
     - Notice for $k \ge 1$, $O_k = \{1,\dots,n\}\setminus\{k\}$ has size $N_k = n - 1 = 3 < 4$, so the 4-distinct-index sum $\sum_{x,y,z,w \in O_k \text{ distinct}}$ is EMPTY and $(N_k)_4 = 3 \cdot 2 \cdot 1 \cdot 0 = 0$!
     - Check whether $q_1(n)$ vanishes at $n = 4$ AND whether the exact polynomial identity at $n = 4$ holds **WITHOUT** that term (no hidden $0/0$ sleight of hand!) AND whether any denominator in `A0_*` or `A1_*` vanishes at $n = 4$ or any integer $n \ge 4$!
   - **Check 2 — Independent Free $*$-Algebra Expansion (Exact `sympy` / `Fraction`)**:
     - Do **NOT** trust orbit-counting shortcuts without proving them!
     - Independently expand the ENTIRE RHS in the **free noncommutative $*$-algebra** $\mathbb{Q}\langle A_0, A_1, \dots, A_n \rangle$ (with $A_k^* = A_k$ and substituting $A_0 = 1 - \sum_{i=1}^n A_i$) for **$n = 4, 5, 6, 7$** using a completely independent implementation, and verify **exact coefficient-by-coefficient equality** with $c_n \cdot 1 - \varepsilon S_4(A_1, \dots, A_n)$ for BOTH $\varepsilon = +1$ (U4) and $\varepsilon = -1$ (L4)!
     - ALSO independently derive the **symbolic-in-$n$ polynomial identity** across ALL $S_n$-orbits of words of length $\le 5$ in $\{A_1, \dots, A_n\}$ (after substituting $A_0 = 1 - \sum_{i=1}^n A_i$), proving the identity holds for **ALL integers $n \ge 4$** (remember: a polynomial in $n$ of degree $\le D$ that agrees at $D + 1$ points agrees identically — verify BOTH directly symbolically AND by degree bound!).
   - **Check 3 — Exact Non-Floating-Point PSD Certification for ALL $n \ge 4$ (Explicit $LDL^T$ Decomposition!)**:
     - For EVERY Gram matrix block (`A0_triv`, `A0_std`, `A0_sym2`, `A1_triv`, `A1_std`, `A1_sym2`) in BOTH U4 and L4:
       - Compute an **EXACT symbolic rational $LDL^T$ (or $P L D L^T P^T$ with kernel row/column separated!) factorization** over $\mathbb{Q}(n)$!
       - Verify $G(n) = L(n) D(n) L(n)^T$ **identically in $\mathbb{Q}(n)$**!
       - Verify EVERY diagonal entry $d_j(n)$ of $D(n)$ is $\ge 0$ for **ALL real $n \ge 4$** using **elementary polynomial positivity** in $s = n - 4 \ge 0$ (all coefficients nonnegative in $s$, or exact Sturm / sum-of-squares certificate if any coefficient is negative — check specifically the `L:A0_triv` $2 \times 2$ minor!).
       - Verify every denominator in $L(n)$ and $D(n)$ is strictly positive for ALL $n \ge 4$!
       - **Save the exact verified $LDL^T$ factors to `workspace/ldlt_exact.json`** (this will make Lean 4 formalization effortless!!).
   - **Check 4 — Operator-Theoretic & Edge-Case Audit**:
     - Verify every step from the algebraic identity to the Recht–Ré operator-norm theorem for ALL complex Hermitian PSD $d \times d$ matrices $A_1, \dots, A_n \succeq 0$ (including $d = 1$, $P_1 = 0$, singular $P_1$, non-commuting complex Hermitian matrices with complex phases!):
       - Does $\sum_{i,j} G_{ij} e_i^* A_k e_j \succeq 0$ hold for **COMPLEX** Hermitian matrices $A_k \succeq 0$ when $G$ is **REAL** symmetric PSD? (Prove via $G = \sum_r d_r \ell_r \ell_r^T$ with $d_r \ge 0, \ell_r \in \mathbb{R}^m \implies \sum_{i,j} G_{ij} e_i^* A_k e_j = \sum_r d_r (\sum_i \ell_{r,i} e_i)^* A_k (\sum_i \ell_{r,i} e_i) \succeq 0$ because $B^* A_k B \succeq 0$ for ANY complex matrix $B$ and Hermitian $A_k \succeq 0$!!).
       - Verify the scaling reduction: if $P_1 = \sum_{i=1}^n A_i$ has $\|P_1\|_{\mathrm{op}} = \lambda > 0$, then $\tilde A_i = A_i / \lambda$ satisfies $\tilde A_i \succeq 0$ and $\sum \tilde A_i = P_1 / \lambda \preceq I$, so $A_0 := I - \sum \tilde A_i \succeq 0$, yielding $-c_n I \preceq S_4(\tilde A) \preceq c_n I$. Since $S_4(\tilde A)$ is Hermitian, $\|S_4(\tilde A)\|_{\mathrm{op}} \le c_n$, and multiplying by $\lambda^4 = \|P_1\|_{\mathrm{op}}^4$ gives $\|S_4(A)\|_{\mathrm{op}} \le c_n \|P_1\|_{\mathrm{op}}^4 = \frac{n(n-1)(n-2)(n-3)}{n^4} \|P_1\|_{\mathrm{op}}^4 = n^{\underline{4}} \|(\frac{1}{n} P_1)^4\|_{\mathrm{op}}$! (Check also $\|P_1^4\|_{\mathrm{op}} = \|P_1\|_{\mathrm{op}}^4$ for Hermitian $P_1 \succeq 0$, and $P_1 = 0 \implies A_i = 0 \implies S_4 = 0$!).
     - Run independent randomized complex Hermitian numerical tests (`n = 4, 5, 6, 8, 12`, `d = 1, 2, 3, 5`, including $A_0 = 0$ AND $A_0 \succ 0$ AND rank-deficient $A_k$) verifying BOTH the identity (`err < 1e-13`) AND each $LDL^T$ summand is individually PSD (`min_eig > -1e-13`)!

2. **Deliverables (MANDATORY)**:
   - `src/referee_r1_verify.py` (clean, self-contained, `OPENBLAS_NUM_THREADS=1`, `<= 90s`, `flush=True`, log in `workspace/logs/referee_r1_verify.log`).
   - `workspace/ldlt_exact.json` (exact symbolic rational $LDL^T$ factors for all 12 blocks across U4 and L4, plus explicit nonnegative-in-$s$ polynomials!).
   - `workspace/referee_r1_report.md` (detailed adversarial audit covering all 4 checks, any minor wording/contract issues found, and exact Lean 4 readiness notes).
   - `workspace/referee_r1_verdict.json`:
     ```json
     {
       "round": 1,
       "verdict": "PASS | FAIL",
       "n4_edge_case_clean": true,
       "free_algebra_exact_n4_to_n7": true,
       "symbolic_all_n_identity_verified": true,
       "exact_ldlt_psd_all_n_ge_4": true,
       "operator_norm_reduction_airtight": true,
       "blocking_issues": [],
       "minor_notes": [],
       "summary": "..."
     }
     ```
