# Step 17: Independent Hostile Audit of Step 16 Results (`k = 2` Phase Transition, Sharp Lemma K, Theorem C, $S^{(n-2,2)}$ $3/(2\pi^2)$ Bound, `W_{5,5} <= I`) + Timeboxed `m = 8` Pruned-L9 Probe

You are acting as an **INDEPENDENT HOSTILE REFEREE** in `D:\AutoMath\recht_re4` (plus running a strictly timeboxed 5-minute diagnostic for `m = 8` pruned L9).

**STRICT ZERO-SHARED-CODE & ISOLATION RULES**:
1. Write your OWN independent scratch verifier `D:\AutoMath\recht_re4\src\s16_referee_verify.py` (using ONLY Python stdlib `fractions`, `json`, `math`, `itertools`, plus `numpy`/`sympy`).
   - **FORBIDDEN**: DO NOT import or copy code from `src/wv_*.py`, `src/m8_*.py`, `src/m5_n5_upper_cert.py`, `src/m6_*.py`, `src/m7_*.py`, or `src/ncsos_lib.py`!
2. **DO NOT** touch or modify ANY file under `AutoMath/` or any existing certificate JSON in `workspace/`.
3. **DO NOT** write any files to `C:`. Use `D:\python\python.exe`.

---

## Audit 1 — `k = 2` Second Inequality (`workspace/step16_report.md` §1–§2)
Check EVERY item ruthlessly from scratch:
1. **Sharp Lemma K ($\kappa_n = (\sqrt{n} + 1)/2$)**:
   - Line-by-line audit of the 5-step proof in `workspace/step16_report.md` §2.3! Specifically check Step 2 (`<xi_a, C_a xi_a> >= r_a^2 / a_a`), Step 3 (`sum_b zeta_b = 0`, double Cauchy–Schwarz giving `b != a` part `>= e_a z_a / (1 - z_a)` — watch carefully for `z_a = 1`, `a_a = 0`, complex vs real inner products, and whether `C_a` is Hermitian PSD!), Step 4 (minimization over `y_a` at fixed `z_a` giving `g(z) = 2 z^{3/2}/(1 + sqrt(z))`), and Step 5 (convexity of `g(z)` on `(0, 1)` and equality at simplex $m = n, x = 1/\sqrt{n}$)!
   - Also stress-test Lemma K on 5,000 random complex Hermitian PSD tuples ($n = 2..10, d = 2..8$) to confirm zero violations of $\lambda_{\max}(P)^2 / \lambda_{\max}(T) \le (\sqrt{n}+1)/2$!
2. **Exact Certificates for `n = 29..37` (`workspace/s16_k2_cutcert_n29.json` .. `n37.json`)**:
   - Independently verify EVERY ONE of the 9 certificates `n = 29..37` from raw definitions: check exact zero residual on all 168 word orbits, exact PSD (`Fraction` $LDL^T$) of every Gram block after kernel pinning, AND confirm that the cut `c_K I - P >= 0` used in each certificate satisfies $c_K \ge \sqrt{(\sqrt{n}+1)/2}$ (strictly valid under Lemma K when $T \preceq I$)!
   - Spot-check concrete random complex PSD $3 \times 3$ matrices at `n = 29` and `n = 37`!
3. **Exact Rational Counterexamples for `n = 50, 51, 52, 100` & Rank-1 `n = 2056` + All `n >= 52` Proof**:
   - Reconstruct every matrix densely from `workspace/s16_k2_witness_n50_N1.json`, `s16_k2_witness_n51_N1.json`, `s16_k2_witness_n51_N2.json`, and `s16_k2_rational_witnesses.json`!
   - Verify in **EXACT `Fraction` arithmetic**: every $A_a$ is symmetric PSD (`LDL^T`), compute exact $P, Q, T, W = T - Q$, verify exact upper bound $\mu I - T \succeq 0$ (`LDL^T` on the FULL space!), and verify $\langle \psi, W \psi \rangle / \|\psi\|^2 > (1 - 1/n) \mu$!
   - Verify the closed-form proof for ALL $n \ge 52$ (§2.2) AND Theorem C ($1 - \rho_n = \Theta(n^{-3/2})$, §2.4 — checking BOTH the lower bound $1 - \rho_n \ge 2/(n(\sqrt{n}+1))$ and the upper bound $54/(r^2(r+30))$ on $T_\phi \ge T_\eta, T_{\mathrm{std}}$ for all $r \ge 1$)!
   - Check whether the `n = 100` (`d = 81`) or `n = 52` (`d = 51`) rational witness is cleanest to formalize in Lean 4 (`AutoMath/WeakVarK2`, note: `n = 52` or `n = 100` via $S_m$-symmetry in Lean needs NO `52`- or `81`-dimensional dense matrix computation if we work in $\mathbb{R}\phi \oplus \mathbb{R}\eta \oplus \mathbb{R}^m$ just like `WeakVar77`!).

## Audit 2 — Channel 17 ($S^{(n-2,2)}$ Upper Bound) & `W_{5,5} <= I` (`n_0^+(5) = 5`)
1. **`W_{5,5} <= I` (`workspace/m5_n5_upper_cert.json`)**:
   - Independently expand all weighted squares over words of length $\le 2$ in $\{1..5\}$, verify exact zero residual on all 51 orbit classes of `I - W_{5,5}` as exact rationals, verify exact kernel vector at `A_i = I/5`, verify exact positive `Fraction` $LDL^T$ pivots on every block, AND spot-check on random complex $3 \times 3$ PSD tuples (error `< 1e-12`)! Confirm `n_0^+(5) = 5` is 100% established!
2. **$S^{(n-2,2)}$ $3/(2\pi^2)$ Upper-Side Family**:
   - Independently verify the transfer matrix, PSD conditions, exact rational witnesses `workspace/s16_m8_n9_upper_rational.json` (`(8, 9)`) and `workspace/s16_m8_n10_upper_rational.json` (`(8, 10)`) via exact `Fraction` `LDL^T` and exact evaluation of $W_{8,9}$ and $W_{8,10}$, AND audit every line of the general $n < 3/(1 - \cos(2\pi/m))$ proof in `step16_report.md` §3!

## Mission 3 — STRICTLY TIMEBOXED (<= 5 MIN) `m = 8` Pruned-L9 (`P0`/`P1`) Feasibility Probe
Read `workspace/duet_m8_and_audit_report.md` (§1.4) and `src/m6_pruned_l7_check.py`:
- Spend **AT MOST 5 MINUTES** testing whether pruned L9 basis **`P0`** (injective words $\le 4$: largest block `30`, 583 equalities after `G_k^{44} = G_0^{44}`) or **`P1`** (all $\le 3$ plus `abcd`: largest block `44`, 1,352 equalities) solves in `clarabel` at **`(8, 14)` lower**, **`(8, 15)` lower**, and **`(8, 11)` upper**, **`(8, 12)` upper**!
- If building the `P0` block table takes > 3 minutes or runs into complexity, STOP immediately and record the exact diagnostic so this never delays our referee report!

---

## Required Outputs
1. `D:\AutoMath\recht_re4\src\s16_referee_verify.py` — Standalone zero-import independent verifier (exits `0` iff all audited claims pass).
2. `D:\AutoMath\recht_re4\workspace\s16_referee_verdict.json` & `workspace\s16_referee_report.md` — Clear `PASS` / `CONDITIONAL` / `FAIL` verdict on every audited theorem, Lean 4 recommendation for `AutoMath/WeakVarK2`, and the `m = 8` pruned-L9 probe outcome!
