# Project `recht_re4` — Step 2B: Independent Hostile Referee Review (Round 2 — Final Pre-Lean Gate)

You are the **SECOND independent hostile referee** (fresh session, zero shared context with the author or Referee 1). Your sole job is to find ANY remaining flaw, hidden assumption, notation mismatch, edge case, or formalization trap BEFORE we freeze `Statement.lean` and begin Lean 4 formalization.

Read ONLY:
1. `CLAUDE.md`
2. `workspace/conjecture_contract.md`
3. `workspace/step1_proof_blueprint.md`
4. `workspace/certificate_exact.json`
5. `workspace/ldlt_exact.json`
6. `workspace/referee_r1_report.md`
7. `papers/2612.13728_src/sections/introduction.tex` (to verify exact statement alignment with Recht–Ré COLT 2012 & Lai–Lim 2020 & Zhao 2026!)

**DO NOT run, import, or trust ANY script in `src/`!** Write your own completely independent verifier `src/referee_r2_verify.py` (<= 60s, `OPENBLAS_NUM_THREADS=1`, `flush=True`).

## Round 2 Adversarial Audit Checklist (5 Mandatory Independent Checks)
1. **Exact Statement Alignment with Recht–Ré (2012) & Zhao (`2612.13728`)**:
   - Check the EXACT published statement of Recht–Ré's $m = 4$ conjecture:
     $$\left\|\frac{(n-4)!}{n!} \sum_{\substack{1 \le i_1,i_2,i_3,i_4 \le n \\ \text{distinct}}} A_{i_1} A_{i_2} A_{i_3} A_{i_4}\right\|_{\mathrm{op}} \le \left\|\left(\frac{1}{n}\sum_{i=1}^n A_i\right)^4\right\|_{\mathrm{op}}$$
     for all $n \ge 4$, all $d \ge 1$, and all $d \times d$ complex Hermitian PSD (and hence also real symmetric PSD) matrices $A_1, \dots, A_n \succeq 0$.
   - Confirm:
     - Is the number of distinct 4-tuples $(i_1, i_2, i_3, i_4)$ equal to $n(n-1)(n-2)(n-3) = n!/(n-4)!$?
     - Is the constant $c_n = \frac{n(n-1)(n-2)(n-3)}{n^4}$ 100% exact?
     - Does $\left\|\left(\frac{1}{n} P_1\right)^4\right\|_{\mathrm{op}} = \frac{1}{n^4}\|P_1\|_{\mathrm{op}}^4$ hold for EVERY Hermitian PSD matrix $P_1 \succeq 0$ (even singular $P_1$)?
     - Does $-c_n I \preceq S_4(\tilde A) \preceq c_n I$ for Hermitian $S_4(\tilde A)$ imply $\|S_4(\tilde A)\|_{\mathrm{op}} \le c_n$?
     - **CRITICAL**: Check whether the theorem ALSO holds for **infinite-dimensional bounded positive operators on any complex Hilbert space** (or any unital $C^*$-algebra!), since our NC-SOS identity uses ONLY $*$-algebra axioms and $B^* A_k B \succeq 0$!
2. **Independent Verification of `workspace/ldlt_exact.json` (Zero Shared Code!)**:
   - Read `workspace/ldlt_exact.json` and `workspace/certificate_exact.json`.
   - Independently verify for ALL 12 Gram blocks (U4 and L4):
     1. Exact rational matrix equality $L(n) D(n) L(n)^T = G(n)$ in $\mathbb{Q}(n)$ (accounting cleanly for any permutation/kernel row)!
     2. Every denominator in $L(n)$ and $D(n)$ is strictly positive for ALL integers $n \ge 4$!
     3. Every diagonal entry $d_j(n)$ of $D(n)$ is $\ge 0$ for **ALL integers $n \ge 4$** — AND check specifically whether EVERY $d_j(n)$ has an **elementary positivity proof in $s = n - 4 \ge 0$** (all nonnegative Taylor coefficients in $s$, OR explicit SOS/monotonicity decomposition for `L:A0_triv` so Lean 4 `nlinarith` / `positivity` closes it in 2 lines without Sturm's theorem!!).
3. **Independent Verification of the Exact $LDL^T$-Expanded Sum-of-Squares Identity (Directly From $L, D$ Without Intermediate $G$!)**:
   - Using ONLY the explicit $LDL^T$ linear combinations $h_{k, r} = \sum_i L_{i, r}(n) e_i$, expand
     $$\sum_{k=0}^n w_k \sum_r d_{k, r}(n) \, h_{k, r}^* A_k h_{k, r}$$
     DIRECTLY in the free $*$-algebra (with $A_0 = 1 - \sum_{i=1}^n A_i$) for $n = 4, 5, 6, 7$ AND symbolically across all $n \ge 4$ (by independent exact expansion + checking exact match against $c_n \cdot 1 - \varepsilon S_4$)!
   - Also test on $d = 1$ (scalar case!), $d = 2, 3, 5$ complex Hermitian PSD matrices, including:
     - $A_i = I/n$ (exact tightness point of U4: verify LHS = RHS = $0$!),
     - $A_1 = \dots = A_n = 0$ ($P_1 = 0$),
     - $A_1 = I, A_2 = \dots = A_n = 0$ (all mass on one matrix),
     - Jinze Zhao's `2612.13728` $2 \times 2$ rank-1 quadruple (verify $S_4 = -I/16$ and every $LDL^T$ summand is PSD!).
4. **Contract & Literature Accuracy Check**:
   - Flag any imprecise sentence in `workspace/conjecture_contract.md` or `workspace/step1_proof_blueprint.md` so we fix them before freezing `Statement.lean` and writing articles.
5. **Lean 4 Formalization Blueprint Check**:
   - Confirm that the exact $LDL^T$ representation in `workspace/ldlt_exact.json` is directly formalizable in Lean 4 with **zero floating point, zero axioms, zero `sorry`, zero `native_decide`**, and sketch the cleanest Lean 4 module breakdown (e.g., `Statement.lean` + `AlgebraicIdentity.lean` + `Positivity.lean` + `Solution.lean`).

## Required Deliverables
- `src/referee_r2_verify.py` (log in `workspace/logs/referee_r2_verify.log`).
- `workspace/referee_r2_report.md`.
- `workspace/referee_r2_verdict.json`:
  ```json
  {
    "round": 2,
    "verdict": "PASS | FAIL",
    "statement_matches_recht_re_2012": true,
    "ldlt_identity_and_positivity_verified": true,
    "direct_sos_expansion_verified_all_n": true,
    "edge_cases_and_complex_hermitian_verified": true,
    "ready_for_lean4_formalization": true,
    "blocking_issues": [],
    "minor_notes": [],
    "summary": "..."
  }
  ```
