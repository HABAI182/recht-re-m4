# Hostile Referee Round 1 for `m = 7` Exact Threshold (`n_0(7) = 11`, `n_0^+(7) = 9`) & General-$m$ `2/π²` Asymptotic Lower-Bound Theorem

You are acting as a **HOSTILE, ZERO-TRUST REFEREE** in `D:\AutoMath\recht_re4`.
Your job is to **TRY TO BREAK** every single mathematical claim in `workspace/step10_verdict.json` (Mission 2: `m = 7` uniform certificates & counterexamples) AND `workspace/duet_asymptotic_scaling_report.md` (Duet Channel 13's brand-new $S_n$-equivariant family giving $n_0^-(m) > \frac{2}{\pi^2} m^2 - 1$ for all $m \ge 5$ and $n_0^+(m) > \frac{1}{2\pi^2} m^2 - 1$ for all $m \ge 20$).

**STRICT ZERO-SHARED-CODE & ISOLATION RULES**:
1. Write your OWN completely independent scratch verifier `D:\AutoMath\recht_re4\src\m7_referee_r1_verify.py` (using ONLY Python stdlib `fractions`, `json`, `math`, `itertools`, plus `numpy`/`sympy`).
   - **FORBIDDEN**: DO NOT import ANYTHING from `src/m6_*.py`, `src/m7_*.py`, `src/ncsos_lib.py`, `src/cert_lib.py`, `src/wv_*.py`, or `src/rr_lib.py`!
2. **DO NOT** modify `AutoMath/RechtRe4/`, `AutoMath/RechtRe5/`, `AutoMath/WeakVar77/`, or any certificate JSON file in `workspace/`.
3. **DO NOT** write any files to `C:`. Use `D:\python\python.exe`.

---

## Audit 1 — Exact Algebraic Identity & All-$n$ Positivity of `m7_uniform_cert_L.json` (`n >= 11`) & `m7_uniform_cert_U.json` (`n >= 9`)
1. Independently re-derive the 1,156-pattern symbolic identity for
   $$I \pm W_{7,n} = \sum_{u,v} K_0(u,v) u^* A_0 v + \sum_{k=1}^n \sum_{u,v} K_1^{(k)}(u,v) u^* A_k v$$
   with $W_{7,n} = \frac{n^7}{(n)_7} \sum_{\text{distinct}} A_{i_1}\cdots A_{i_7}$, $A_0 = I - \sum_{i=1}^n A_i$ — verify ZERO residual on ALL 1,156 word patterns of length $\le 7$ as exact rational functions of $n$ for BOTH `L` and `U`!
2. Concrete matrix spot-check: generate random complex Hermitian PSD matrices $A_1, \dots, A_n \in M_d(\mathbb{C})$ ($d = 2, 3$, both $A_0 = 0$ and $A_0 \succ 0$) at $n = 9, 10$ (Upper) and $n = 11, 12$ (Lower), compute $W_{7,n}$ directly by summing injective 7-tuples (or exact DP over subsets for speed at $n = 11, 12$!), and verify `max_abs((I ± W_{7,n}) - RHS) < 1e-12`!
3. Independently verify ALL 14 isotypic blocks for `L` (`n >= 11`) and ALL 14 isotypic blocks for `U` (`n >= 9`) via **EXACT `Fraction` $LDL^T$** on `s = n - n_0` polynomial coefficient matrices (or seamless Möbius subintervals covering `[0, 1/n_0]` with ZERO gaps!) AND exact forced kernel vector `y_w = n^{-|w|}` for `U:Ak_0`!
4. Verify full unreduced kernels $K_0(n), K_1(n)$ at $n = 11$ (Lower) and $n = 9$ (Upper) are symmetric PSD with exact expected nullity (`0` for `L`, `1` for `U:K_1`), and confirm negative controls: `L` is NOT PSD at `n = 10` and `U` is NOT PSD at `n = 8`!

## Audit 2 — Exact Counterexamples for `m = 7` (`n = 7, 8, 9, 10` Lower; `n = 7, 8` Upper)
Independently verify in **EXACT `Fraction` / `sympy` arithmetic**:
1. Lower failures:
   - `(7, 7)`, `(7, 8)`, `(7, 9)` De Sa (`-337/216`, `-64/49`, `-559/512`) + pure-$\mathbb{Q}$ $\kappa$ variants if needed.
   - `(7, 10)` from `workspace/m7_witness_n10_rational.json` AND Duet Channel 13's `(7, 10)` witness ($\beta = 1/16, \kappa^2 = 1/6 \implies -1859375/1769472$): verify PSD (`LDL^T`), $\sum A_j = 10 I$ (or exact $\lambda_{\max}(\sum A_j / 10)$!), AND exact evaluation of $W_{7,10}$ (confirming strict violation `> 1`!).
2. Upper failures:
   - `(7, 7)` from `workspace/m7_witness_upper_n7.json` AND `(7, 8)` from `workspace/m7_witness_upper_n8.json`: verify PSD (`LDL^T`), exact normalization (`sum A_j <= nI` or exact ratio `λ_max(W) / λ_max((sum A_j)/n)^7 > 1`), AND exact matrix product evaluation (brute-force over all `7! = 5040` tuples at `(7, 7)` and exact DP / all `8! = 40320` tuples at `(7, 8)`!!)!

## Audit 3 — Hostile Verification of Duet Channel 13's Brand-New `2/π²` Asymptotic Theorem (`workspace/duet_asymptotic_scaling_report.md`)
Verify EVERY algebraic step and exact witness of Channel 13's theorem:
1. Check Lemma 1 (transfer matrix $M = \begin{pmatrix} 1 & -\kappa \\ \kappa & 1 - 2\beta \end{pmatrix}$ and recurrence $c_{k+2} = (2-2\beta) c_{k+1} - (1-2\beta+\kappa^2) c_k$) symbolically AND against explicit brute-force matrix multiplication at `(5, 5)`, `(6, 7)`, `(6, 8)`, `(7, 10)`!
2. Check PSD of $A_j = I - \beta P + \beta n z_j z_j^T + \kappa\sqrt{n}(u z_j^T + z_j u^T)$ on $\mathbb{R}^n$ for $\beta \in (-\frac{1}{n-1}, \frac{1}{n})$ and $\kappa^2 = \frac{1+\beta(n-2)}{n-1}$, AND exact $\sum A_j = nI$!
3. Check the closed form $c_m = \rho^m (\cos(m\varphi) + \frac{\beta}{\omega}\sin(m\varphi))$, the monotonicity of $\varphi(\beta)$ on $I_n$, the IVT proof that $m s_n > j\pi \implies (-1)^j c_m > 1$ with $s_n = \arcsin(\sqrt{2n-1}/n)$, AND EVERY inequality in the corollary:
   - $n_0^-(m) > \frac{2}{\pi^2} m^2 - 1$ for ALL $m \ge 5$ (check `m = 5..30` numerically & algebraically!);
   - $n_0^+(m) > \frac{1}{2\pi^2} m^2 - 1$ for ALL $m \ge 20$ (check `m = 20..40`!);
   - Diagonal $n = m$: lower fails for ALL $m \ge 5$, upper fails for ALL $m \ge 20$ (verify the `m = 5` and `m = 20` edge cases strictly!).
4. Independently verify ALL FIVE exact rational witnesses in Channel 13's table:
   `(6, 8)` (`-294151/296352`), `(7, 10)` (`-1859375/1769472`), `(8, 13)` (`-7518028007/7256313856`), `(9, 17)` (`Y_9 / 320^9`), `(10, 21)` (`-19103419735776/19073486328125`)!

---

## Required Outputs
1. `D:\AutoMath\recht_re4\src\m7_referee_r1_verify.py` — Standalone zero-import independent verifier (exits `0` only if ALL checks pass).
2. `D:\AutoMath\recht_re4\workspace\m7_referee_r1_verdict.json` — Strict JSON with `"verdict": "PASS" | "CONDITIONAL" | "FAIL"` covering Audits 1–3.
3. `D:\AutoMath\recht_re4\workspace\m7_referee_r1_report.md` — Concise hostile referee report (noting any exact Lean 4 simplification / `s = n - n_0` polynomial multipliers for `m = 7` too!).
