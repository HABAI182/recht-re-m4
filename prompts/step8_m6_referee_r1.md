# Hostile Referee Round 1: Zero-Trust Independent Audit of Recht–Ré `m = 6` Uniform Certificates (`n_0(6) = 8`) & Pure-$\mathbb{Q}$ `weak-variance-conj` Counterexamples

You are acting as a **HOSTILE, ZERO-TRUST REFEREE** in `D:\AutoMath\recht_re4`.
Your job is to **TRY TO BREAK** every single mathematical, representation-theoretic, rational-arithmetic, and numerical claim in `workspace/step7_blueprint.md` and `workspace/step7_verdict.json`.

**STRICT INDEPENDENCE & ISOLATION RULES**:
1. Write your OWN completely independent scratch verification script `D:\AutoMath\recht_re4\src\m6_referee_r1_verify.py` (using ONLY Python stdlib `fractions`, `json`, `math`, `itertools`, plus `numpy`/`sympy`).
   - **FORBIDDEN**: DO NOT import ANYTHING from `src/m6_*.py`, `src/ncsos_lib.py`, `src/cert_lib.py`, `src/wv_*.py`, or `src/rr_lib.py`! Re-derive every formula, orbit expansion, Specht projector / Young basis, Möbius interval covering, and exact matrix multiplication from scratch!
2. **DO NOT** modify `AutoMath/RechtRe4/`, `AutoMath/RechtRe5/`, or any certificate JSON file in `workspace/`.
3. **DO NOT** write any files to `C:`. Use `D:\python\python.exe`.

---

## Audit Targets (Check EVERY Single Item Ruthlessly!)

### Audit 1 — Exact Algebraic Identity of `m6_uniform_cert_L.json` (all `n >= 8`) & `m6_uniform_cert_U.json` (all `n >= 7`)
1. Read the schema of `workspace/m6_uniform_cert_L.json` and `workspace/m6_uniform_cert_U.json` directly.
2. **Independent Algebraic Check (Concrete Matrix Spot-Check FIRST — Catches ANY Normalization / Convention / Sign Bug Instantly!)**:
   - Generate random complex Hermitian PSD matrices $A_1, \dots, A_n \in M_d(\mathbb{C})$ with $\sum_{i=1}^n A_i \preceq I$ and $A_0 = I - \sum_{i=1}^n A_i \succeq 0$ (both $A_0 = 0$ and $A_0 \succ 0$, at $d = 2, 3$ and $n = 7, 8, 9$).
   - Explicitly form the FULL matrix $W_{6,n} = \frac{n^6}{(n)_6} \sum_{(i_1,\dots,i_6)\text{ distinct}} A_{i_1}\cdots A_{i_6}$ directly from the definition!
   - Explicitly evaluate the FULL RHS matrix $\sum_{u,v} K_0(u,v) u^* A_0 v + \sum_{k=1}^n \sum_{u,v} K_1(u,v) u^* A_k v$ directly from the certificate's $K_0, K_1$ evaluated at that $n$!
   - Check `max_abs( (I + W_{6,n}) - RHS_L ) < 1e-12` at `n = 8, 9` and `max_abs( (I - W_{6,n}) - RHS_U ) < 1e-12` at `n = 7, 8, 9`!
   - **ALSO** check that the FULL unreduced kernel matrices $K_0(n)$ (size $(1+n+n^2+n^3) \times (1+n+n^2+n^3)$? Wait: at $n=7$, $1+7+49+343 = 400$! At $n=8$, $585$!) and $K_1(n)$ (size $400$ at $n=7$, $585$ at $n=8$) are **EXACTLY SYMMETRIC AND PSD** (`min_eig >= -1e-12`) at $n = 7$ (Upper), $n = 8$ (Lower & Upper), $n = 9$ (Lower & Upper)!
     - Note: Check the exact rank / nullspace of $K_1^U(n)$ at $n = 7, 8$! Does it have ONLY the expected uniform-point zero eigenvalue (and NO hidden negative eigenvalues on any missed irrep)?!
3. **Independent Symbolic Identity Check for ALL $n$**:
   - Independently re-derive the word-pattern expansion of $\sum_{u,v} K_0(u,v) u^* A_0 v + \sum_k \sum_{u,v} K_1(u,v) u^* A_k v$ as exact rational functions of $n$ (using `A_0 = 1 - sum_k A_k`!) and verify ZERO residual on EVERY word pattern of length $\le 7$ for BOTH `L` and `U`!

### Audit 2 — Rigorous Positivity Proof for ALL Real $n \ge n_0$ (Representation Theory + Möbius Intervals + Exact Pivots)
1. **Isotypic Completeness Check**:
   - Independently verify that the 14 isotypic blocks (7 for $K_0$ under $S_n$, 7 for $K_1$ under $S_{n-1}$) span the ENTIRE space of words of length $\le 3$ for ALL integers $n \ge 7$ (and note explicitly why $n \ge 7$ ensures $N = n-1 \ge 6$ so all partitions $\lambda$ occurring in $M^{(N-k, 1^k)}$ for $k \le 3$ are valid Young diagrams with NO missing irreps!).
   - Verify the exact Gram/orthogonality formulas between the isotypic basis vectors $F_p$ and the word kernels $K_0, K_1$ — check that NO normalization factor changes sign or vanishes on $n \ge 7$!
2. **Interval Covering & Möbius Transformation Check**:
   - Verify that for EVERY single block (all 14 for `L`, all 14 for `U`), the certificate's declared subintervals $[a_j, b_j]$ cover the ENTIRE closed interval $[0, 1/n_0]$ with **ZERO GAPS** ($a_0 = 0$, $b_{\text{last}} = 1/n_0$, $a_{j+1} \le b_j$ for all $j$)!
   - Re-evaluate each block matrix $M(x)$ independently as an exact polynomial in $x = 1/n$, apply the exact Möbius substitution $x = (a_j + b_j t)/(1 + t)$, multiply by $(1+t)^{\deg}$, and check by **EXACT `Fraction` $LDL^T$** that EVERY matrix coefficient $C_r$ of $t^r$ ($r = 0, \dots, \deg$) is strictly positive definite (all pivots $> 0$, or $\ge 0$ with verified PSD)!
   - **CRITICAL CHECK ON `U:Ak_0`**: Verify exact facial reduction — confirm that the eliminated vector is indeed `y_w = n^{-|w|}` and that the reduced $(22 \times 22)$ block is strictly PSD across ALL 8 subintervals covering $[0, 1/7]$, AND that the original $(23 \times 23)$ block satisfies $M_{23}(x) v(x) = 0$ identically as a polynomial in $x$!

### Audit 3 — Exact Counterexamples for `m = 6` (`(6, 6)` & `(6, 7)`) AND `weak-variance-conj` (`(7, 7)`, `(8, 8)`, `(8, 9)`)
1. Independently verify in **EXACT `Fraction` / `sympy` arithmetic** (multiplying explicit matrices!):
   - `m = 6` lower failure at `(6, 6)`: BOTH pure-$\mathbb{Q}$ $6 \times 6$ De Sa (`q = 4/9`, `-736255/531441`) AND Duet Channel 11's $2 \times 2$ Gaussian-integer Bloch octahedron (`-16/15 * I_2`)!
   - `m = 6` upper failure at `(6, 6)`: Duet Channel 11's $3 \times 3$ Gaussian-integer spin-1 octahedron (`+81/80 * I_3`)!
   - `m = 6` lower failure at `(6, 7)`: pure-$\mathbb{Q}$ $7 \times 7$ De Sa (`q = 2/5`, `-15939/15625` AND `q = 11/27`, `-418817152/387420489`) — verifying PSD of $A_j$ via exact $LDL^T$, $\sum A_j = 7 I$, and exact evaluation of $W_{6,7} \mathbf{1}$ (both via the exact step-matrix lemma AND by brute-force sum over all $7!/1! = 5040$ injective 6-tuples!!)!
   - `weak-variance-conj` pure-$\mathbb{Q}$ counterexamples from `workspace/wv_witness_7_7_rational.json`, `wv_witness_8_8_rational.json`, `wv_witness_8_9_rational.json`: independently construct the explicit rational matrices, check exact PSD (`LDL^T`), check exact $\sum B_j = c I$ (unital!), compute exact rational $E_{\mathrm{wo}} \mathbf{1}$ (brute-force at `(7, 7)`: $7! = 5040$ tuples takes < 1s!! And verify exact recursion at `(8, 8)` & `(8, 9)`!), and confirm strict violation $> 1$!

### Audit 4 — Lean 4 Feasibility & Certificate Size Diagnostic
Before finishing, inspect the exact size of `m6_uniform_cert_L.json` and `m6_uniform_cert_U.json` (total nonzero entries, max polynomial degree, max integer bit-length after clearing denominators) and briefly note in `m6_referee_r1_report.md` the cleanest Lean 4 formalization strategy (whether the current `m6_uniform_cert_{L,U}.json` can be formalized directly via orbit-pattern `ℤ[n]` arithmetic in `List Int`, or if any simple pruning/compression cuts size dramatically!).

---

## Required Outputs
1. `D:\AutoMath\recht_re4\src\m6_referee_r1_verify.py` — Standalone zero-import independent verifier (must exit `0` only if ALL checks pass, and print a full structured verification summary).
2. `D:\AutoMath\recht_re4\workspace\m6_referee_r1_verdict.json` — Strict JSON with `"verdict": "PASS" | "CONDITIONAL" | "FAIL"`, detailed sub-check results for Audits 1–3, exact timings, and any defects/gaps found.
3. `D:\AutoMath\recht_re4\workspace\m6_referee_r1_report.md` — Concise hostile referee report + Lean 4 compression assessment.
