# Step 20: Hostile Referee Round 2 for `m = 8` Exact Thresholds (`n_0^-(8) = 14`, `n_0^+(8) = 11`, `n_0(8) = 14`)

You are acting as the **SECOND INDEPENDENT HOSTILE REFEREE (Round 2)** in `D:\AutoMath\recht_re4`.
Round 1 (`workspace/m8_referee_r1_report.md`) passed all 125 checks. Your mission is to verify EVERY mathematical claim of `m = 8` (`n_0^-(8) = 14`, `n_0^+(8) = 11`, `n_0(8) = 14`) by a **completely independent method and zero shared code**!

**STRICT ZERO-SHARED-CODE & ISOLATION RULES**:
1. Write your OWN completely independent scratch verifier `D:\AutoMath\recht_re4\src\m8_referee_r2_verify.py` (using ONLY Python stdlib `fractions`, `json`, `math`, `itertools`, plus `numpy`/`sympy`).
   - **FORBIDDEN**: DO NOT import or copy code from `src/m8_*.py`, `src/m6_*.py`, `src/m7_*.py`, `src/ncsos_lib.py`, `src/cert_lib.py`, OR `src/m8_referee_r1_verify.py`!
2. **DO NOT** touch or modify ANY file under `AutoMath/` or any certificate JSON in `workspace/`.
3. **DO NOT** write any files to `C:`. Use `D:\python\python.exe`.

---

## Mandatory Independent Checks (Different Methods from Round 1!)

### Check 1 — Independent Free-Algebra Identity & Concrete Matrix Verification
1. Independently expand `workspace/m8_p0_uniform_cert_L.json` and `workspace/m8_p0_uniform_cert_U.json` in the free algebra over $P_0 \times P_0$ (with $A_0 = I - \sum_{i=1}^n A_i$), verifying exact zero residual as rational functions of $n$ on ALL reachable word patterns of length $\le 9$ (and confirming NO unreachable pattern receives any nonzero term!).
2. Concrete random complex Hermitian PSD matrix verification ($d = 2, 3, 4$, both $A_0 = 0$ and $A_0 \succ 0$) at $n = 11, 12$ (`U`) and $n = 14, 15$ (`L`), checking exact equality `max_abs((I ± W_{8,n}) - RHS) < 1e-12` AND nonnegativity of every RHS summand!

### Check 2 — Independent All-$n$ Positivity via Direct $s = n - n_0$ Polynomials & Dyadic SDD (No Möbius Subdivision!)
1. Independently rebuild all 24 isotypic blocks (12 for $K_0$ under $S_n$, 12 for $K_1$ under $S_{n-1}$) using **Young character projectors / Murnaghan–Nakayama characters** (verifying character orthogonality & idempotence on $S_8, S_9$ and full dimension sum $= |P_0|$ for all $N \ge 8$!).
2. Express each block (after cancelling positive factors and applying positive $n$-power multipliers if needed, with exact kernel pinning $y_w = n^{-|w|}$ for `U:Ak_0`) directly in **$s = n - 14$** (`L`) and **$s = n - 11$** (`U`, allowing finite exact point checks if `U:Ak_0` needs a tail split!), and verify EVERY constant coefficient matrix by BOTH exact `Fraction` $LDL^T$ AND exact lower-triangular dyadic $T$ (`T^T C T` strictly diagonally dominant)!
3. Also verify negative controls: `L` NOT PSD at `n = 13`, `U` NOT PSD at `n = 10`, tampered coefficient rejected, wrong sign rejected!

### Check 3 — Exact Counterexample Verification (`workspace/m8_rational_witnesses.json`)
Independently verify in **EXACT `Fraction` arithmetic** EVERY counterexample in `workspace/m8_rational_witnesses.json`:
- Lower side at `n = 8, 9, 10, 11, 12, 13`: exact PSD (`LDL^T`), $\sum A_j = n I$, and exact evaluation of $W_{8,n} \mathbf{1} = c_8 \mathbf{1}$ with $c_8 < -1$ (cross-checking the recurrence against exact subset-DP over full matrices at `n = 8` and `n = 9`!).
- Upper side at `n = 8, 9, 10`: exact PSD (`LDL^T`), $\sum A_j = n I$, and exact evaluation of $W_{8,n} \mathbf{1} = c_8 \mathbf{1}$ with $c_8 > 1$ (cross-checking the 3-term recurrence against exact subset-DP over full matrices at `n = 8` and `n = 9`!).

---

## Required Outputs
1. `D:\AutoMath\recht_re4\src\m8_referee_r2_verify.py` — Standalone zero-import independent verifier (exits `0` iff ALL checks pass).
2. `D:\AutoMath\recht_re4\workspace\m8_referee_r2_verdict.json` & `workspace\m8_referee_r2_report.md` — Strict `PASS` / `CONDITIONAL` / `FAIL` verdict confirming whether `m = 8` (`n_0^-(8) = 14`, `n_0^+(8) = 11`, `n_0(8) = 14`) is cleared for inclusion as a theorem in the unified paper!
