# Step 19: Hostile Referee Round 1 for `m = 8` Exact Thresholds (`n_0^-(8) = 14`, `n_0^+(8) = 11`, `n_0(8) = 14`)

You are acting as an **INDEPENDENT HOSTILE REFEREE (Round 1)** in `D:\AutoMath\recht_re4`.
Your job is to try to break EVERY mathematical claim in `workspace/step18_verdict.json` (Mission 2: `m = 8` pruned-L9 `P0` uniform rational certificates and all lower/upper counterexamples).

**STRICT ZERO-SHARED-CODE & ISOLATION RULES**:
1. Write your OWN completely independent scratch verifier `D:\AutoMath\recht_re4\src\m8_referee_r1_verify.py` (using ONLY Python stdlib `fractions`, `json`, `math`, `itertools`, plus `numpy`/`sympy`).
   - **FORBIDDEN**: DO NOT import or copy code from `src/m8_*.py`, `src/m6_*.py`, `src/m7_*.py`, `src/ncsos_lib.py`, `src/cert_lib.py`, or any earlier referee script!
2. **DO NOT** touch or modify ANY file under `AutoMath/` or any existing certificate JSON in `workspace/`.
3. **DO NOT** write any files to `C:`. Use `D:\python\python.exe`.

---

## Mandatory Hostile Checks

### Audit 1 — Exact Algebraic Identity of `m8_p0_uniform_cert_L.json` (`n >= 14`) & `m8_p0_uniform_cert_U.json` (`n >= 11`)
1. Inspect the schema of `workspace/m8_p0_uniform_cert_L.json` and `workspace/m8_p0_uniform_cert_U.json` directly.
2. **Symbolic Identity**: Independently expand
   $$I \pm W_{8,n} = \sum_{u,v \in P_0} K_0(u,v) u^* A_0 v + \sum_{k=1}^n \sum_{u,v \in P_0} K_1^{(k)}(u,v) u^* A_k v$$
   over all injective words $u, v \in P_0$ (length $\le 4$) as exact rational functions of $n$ (using $A_0 = I - \sum_{i=1}^n A_i$ and $W_{8,n} = \frac{n^8}{(n)_8} \sum_{\text{distinct}} A_{i_1}\cdots A_{i_8}$), and verify **ZERO residual on EVERY reachable word pattern of length $\le 9$** for BOTH `L` and `U`!
   - **CRITICAL CHECK**: Explicitly verify that NO unexpected length-8 or length-9 word pattern is dropped or missed when expanding $P_0 \times P_0$!
3. **Concrete Matrix Spot-Check**: Generate random complex Hermitian PSD matrices $A_1, \dots, A_n \in M_d(\mathbb{C})$ ($d = 2, 3$, both $A_0 = 0$ and $A_0 \succ 0$) at $n = 11, 12$ (Upper) and $n = 14, 15$ (Lower). Compute $W_{8,n}$ directly (via exact subset-DP over subsets of size $\le 8$, verified against brute-force at a small $n$!) and evaluate the full RHS directly from $K_0, K_1$, confirming `max_abs((I ± W_{8,n}) - RHS) < 1e-12` AND nonnegativity of the RHS!

### Audit 2 — Isotypic Completeness & All-$n$ Positivity of `P0` Kernels
1. **Isotypic Completeness for `P0` (injective words of length $\le 4$)**:
   - Independently verify the exact $S_N$ decomposition of $P_0$ (`N = n` for $K_0$, `N = n - 1` for $K_1$): confirm the 12 shapes `(N-c, μ)` with `|μ| = c <= 4` (`∅; (1); (2),(1^2); (3),(21),(1^3); (4),(31),(2^2),(21^2),(1^4)`), their exact multiplicities (`5, 10, 10, 10, 5, 10, 5, 1, 3, 2, 3, 1` for $K_0$; `15, 30, 25, 25, 9, 18, 9, 1, 3, 2, 3, 1` for $K_1$), and verify that `∑ multiplicity * dim(S^λ) == |P_0|` identically for ALL $N \ge 8$ (so $n \ge 9$, comfortably covering BOTH $n \ge 11$ and $n \ge 14$!).
2. **Exact Positivity for ALL $n \ge n_0$**:
   - Independently rebuild ALL 24 isotypic blocks (12 for $K_0$, 12 for $K_1$) for BOTH `L` (`n >= 14`) and `U` (`n >= 11`) using your own harmonic/polytabloid or Young-projector construction!
   - Confirm exact forced kernel vector `y_w = n^{-|w|}` for `U:Ak_0` identically as a polynomial in $1/n$!
   - Verify exact positive `Fraction` $LDL^T$ pivots on EVERY block across the entire range $[0, 1/n_0]$ (via Möbius subintervals with verified ZERO gaps, OR direct $s = n - n_0$ polynomial coefficient matrices!), AND check positive definiteness of the denominator polynomial on $n \ge n_0$!
   - Verify negative controls: tampered entry rejected, wrong sign rejected, `L` NOT PSD at `n = 13`, and `U` NOT PSD at `n = 10`!

### Audit 3 — Exact Counterexamples for `m = 8` (`n = 8..13` Lower; `n = 8, 9, 10` Upper)
Independently verify in **EXACT `Fraction` arithmetic**:
1. Lower failures at `n = 8, 9, 10, 11, 12, 13`: verify PSD (`LDL^T`), $\sum A_j = n I$, and exact evaluation of $W_{8,n} \mathbf{1} = c_8 \mathbf{1}$ with $c_8 < -1$ (verifying the recurrence against direct matrix multiplication at `n = 8`!).
2. Upper failures at `n = 8` (identity padding from $(6, 6)$ spin-1 octahedron: $+81/80$), `n = 9` (`s16_m8_n9_upper_rational.json`, $> 1.368$), and `n = 10` (`s16_m8_n10_upper_rational.json`, $> 1.115$): verify exact PSD (`LDL^T`), $\sum A_j = n I$, and exact evaluation of $W_{8,n} \mathbf{1} > \mathbf{1}$!

---

## Required Outputs
1. `D:\AutoMath\recht_re4\src\m8_referee_r1_verify.py` — Standalone zero-import independent verifier (exits `0` iff ALL checks pass).
2. `D:\AutoMath\recht_re4\workspace\m8_referee_r1_verdict.json` & `workspace\m8_referee_r1_report.md` — Strict `PASS` / `CONDITIONAL` / `FAIL` verdict with full check counts and details.
