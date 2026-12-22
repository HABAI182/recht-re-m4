# Hostile Referee Round 2: Completely Independent Second-Pass Verification of `m = 6` (`n_0(6) = 8`), Pure-$\mathbb{Q}$ `weak-variance-conj` Counterexamples, and `k = 2` (`n = 3..28`) Certificates

You are acting as the **SECOND INDEPENDENT HOSTILE REFEREE** in `D:\AutoMath\recht_re4`.
Round 1 (`workspace/m6_referee_r1_verdict.json`) passed, so your mission is to **ATTACK EVERY ASSUMPTION ROUND 1 COULD HAVE SHARED OR MISSED** — especially representation-theoretic bridges, normalization/homogenization edge cases, full-spectrum upper bounds on `E_wr` for the non-unital `weak-variance-conj` counterexamples, and the unaudited `k = 2` (`n = 3..28`) certificates!

**STRICT ZERO-SHARED-CODE & ISOLATION RULES**:
1. Write your OWN completely independent scratch verifier `D:\AutoMath\recht_re4\src\m6_referee_r2_verify.py` (using ONLY Python stdlib `fractions`, `json`, `math`, `itertools`, plus `numpy`/`sympy`).
   - **FORBIDDEN**: DO NOT import or copy code from `src/m6_*.py`, `src/ncsos_lib.py`, `src/cert_lib.py`, `src/wv_*.py`, `src/rr_lib.py`, OR `src/m6_referee_r1_verify.py`!
2. **DO NOT** modify `AutoMath/RechtRe4/`, `AutoMath/RechtRe5/`, or any certificate JSON file in `workspace/`.
3. **DO NOT** write any files to `C:`. Use `D:\python\python.exe`.

---

## Mandatory Hostile Checks

### Check 1 — End-to-End Proof Chain for `RechtRe6` (`m = 6`, `n_0(6) = 8`)
Independently verify EVERY logical link from the original conjecture statement to the exact certificates `workspace/m6_uniform_cert_L.json` and `workspace/m6_uniform_cert_U.json`:
1. **Homogenization & Hermiticity**: Confirm that `||(1/(n)_6) sum_{distinct} A_{i_1}...A_{i_6}||_{L2} <= ||(1/n) sum A_i||_{L2}^6` for all PSD $A_1, \dots, A_n \in M_d(\mathbb{C})$ reduces without loss of generality to $A_i \succeq 0$, $\sum A_i \preceq I$, $A_0 = I - \sum A_i \succeq 0$, and $-I \preceq W_{6,n} \preceq I$ (checking `sum A_i = 0` separately and noting reversal symmetry `(A_{i_1}...A_{i_6})^* = A_{i_6}...A_{i_1}` makes $W_{6,n}$ Hermitian).
2. **Direct Polynomial-in-$s$ (`s = n - n_0`) Verification (Zero-Möbius Alternative!)**:
   - Independently re-derive the 1156-pattern symbolic algebraic identity for both `L` and `U` directly from `m6_uniform_cert_{L,U}.json` (using `A_0 = I - sum A_k`).
   - Independently construct the 14 isotypic block matrices $M_\lambda(n)$ using a DIFFERENT basis construction than R1 (e.g., direct Young symmetrizers / character projectors checked against concrete $S_n$ matrices at $n = 7, 8, 9$!), cancel common factors $(1 - j/n)$, express directly in $s = n - 8$ (for `L`) and $s = n - 7$ (for `U`, with `U:Ak_0` checked on exact `n = 7..28` plus shifted tail `s' = n - 29 >= 0`!), and verify by **EXACT `Fraction` $LDL^T$** (AND test R1's dyadic `T^T C T` strict diagonal dominance idea!) that EVERY coefficient matrix is strictly positive definite!
   - **CRITICAL CHECK**: Explicitly verify the **complete operator positivity bridge**:
     For ANY $n \ge n_0$ and ANY $d \ge 1$ and ANY $A_1, \dots, A_n \succeq 0$ with $A_0 = I - \sum A_i \succeq 0$, prove rigorously (no handwaving!) why `K_0(n) >= 0` and `K_1(n) >= 0` (as matrices indexed by words of length $\le 3$) imply
     $$\sum_{u,v} K_0(u,v) u^* A_0 v \succeq 0 \quad\text{and}\quad \sum_{k=1}^n \sum_{u,v} K_1(u,v) u^* A_k v \succeq 0.$$
     (Explicitly verify the Kronecker-product / Gram-factorization $K = \sum_r c_r v_r v_r^T \implies \sum_{u,v} K(u,v) u^* X v = \sum_r c_r (\sum_u v_{r,u} u)^* X (\sum_v v_{r,v} v) \succeq 0$ for any $X \succeq 0$!)
   - Spot-check concrete random Hermitian PSD matrices ($d = 2, 3, 4$, complex entries) at $n = 7, 8, 9, 10$ to confirm exact matrix equality `< 1e-12` AND nonnegativity of the RHS!

### Check 2 — Full-Spectrum Exact Audit of ALL Counterexamples (`m = 6` AND `weak-variance-conj`)
1. **`m = 6` counterexamples**:
   - `(6, 6)` lower: $2 \times 2$ Bloch octahedron (`W = -(16/15) I_2`) AND $6 \times 6$ rational De Sa (`q = 4/9`, `-736255/531441`).
   - `(6, 6)` upper: $3 \times 3$ spin-1 octahedron (`W = +(81/80) I_3`).
   - `(6, 7)` lower: $7 \times 7$ rational De Sa (`q = 2/5`, `-15939/15625`).
   - Verify exact PSD (`LDL^T`), exact $\sum A_j = nI$, and exact brute-force sum (`720` or `5040` tuples) in exact `Fraction` arithmetic!
2. **`weak-variance-conj` pure-$\mathbb{Q}$ counterexamples (`(7, 7)`, `(8, 8)`, `(8, 9)`) — FULL SPECTRUM CHECK (CRITICAL!)**:
   - Referee R1 caught that these matrices are **NOT unital**! Therefore, proving `||E_wo||_op > ||E_wr||_op` requires proving an **EXACT UPPER BOUND ON THE LARGEST EIGENVALUE OF `E_wr` OVER ALL OF $\mathbb{R}^n$** (BOTH the $\mathbf{1}$-eigenspace AND the $\mathbf{1}^\perp$-eigenspace!!).
   - Independently construct the explicit rational matrices $B_1, \dots, B_n$ from `workspace/wv_witness_7_7_rational.json`, `wv_witness_8_8_rational.json`, `wv_witness_8_9_rational.json`.
   - Verify in **EXACT `Fraction` arithmetic**:
     (a) Every $B_j$ is symmetric PSD (`LDL^T`).
     (b) Compute the **EXACT full matrix `E_wr`** (`\Phi^k(I) / n^k`, just $k$ matrix-operator iterations — takes milliseconds in exact `Fraction`!).
     (c) Prove via exact `Fraction` eigen-decomposition (on `span{1}` AND `1^perp` — since $E_{\mathrm{wr}} = \alpha I + \beta J$, check `E_wr - (\alpha I + \beta J) == 0` identically!!) the **EXACT rational value of `lambda_max(E_wr) = max(\alpha, \alpha + n \beta)`**!
     (d) Compute the **EXACT rational value of `1^T E_wo 1 / (1^T 1)`** (brute-force over all `5040` tuples at `(7, 7)`, and exact symmetry-reduced recursion at `(8, 8)` and `(8, 9)`, cross-checked against brute-force at `(7, 7)`!).
     (e) Verify exact strict inequality `1^T E_wo 1 / n > lambda_max(E_wr)`!

### Check 3 — Independent Audit of `weak-variance-conj` $k = 2$ Exact Certificates (`n = 3..28`)
Round 1 did NOT audit `workspace/wv_k2_cert_n*.json`. Independently verify at least **`n = 3, 4, 5, 6, 10, 20, 28`** (and ALL 26 if total runtime < 60s!):
- Verify zero exact rational residual on ALL word orbits for `n(n-1) - (T - Q) = sigma_0 + sum h_a^* A_a h_a + sum f^* (n^2 - T) f`.
- Verify exact PSD (`Fraction` $LDL^T$) of every Gram block after kernel pinning!
- Spot-check the matrix identity on random complex PSD $3 \times 3$ matrices at `n = 3, 4, 5, 6`!

---

## Required Outputs
1. `D:\AutoMath\recht_re4\src\m6_referee_r2_verify.py` — Standalone zero-import independent verifier (must exit `0` only if ALL checks pass).
2. `D:\AutoMath\recht_re4\workspace\m6_referee_r2_verdict.json` — Strict JSON with `"verdict": "PASS" | "CONDITIONAL" | "FAIL"`, full audit results for Checks 1–3, and explicit go/no-go recommendation for freezing `AutoMath/RechtRe6/Statement.lean` & `AutoMath/WeakVar77/Statement.lean`.
3. `D:\AutoMath\recht_re4\workspace\m6_referee_r2_report.md` — Concise second-pass hostile referee report.
