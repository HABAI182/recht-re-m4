# Step 16: Independent Exact Audit of Channel 16 (`k = 2` Large-$n$ Refutation & $\Theta(n^{-3/2})$ Rate) + Channel 17 ($S^{(n-2,2)}$ $3/(2\pi^2)$ Upper Bound) + Exact `(5, 5)` Upper Check

You are working in `D:\AutoMath\recht_re4` with Python `D:\python\python.exe`, `clarabel` in `D:\AutoMath\recht_re4\workspace\pylibs`, `sympy`, `numpy`, `scipy`, and RTX 5060 GPU (`cuda:0`).

**STRICT ISOLATION RULES**:
1. **DO NOT** touch or modify ANY file inside `AutoMath/RechtRe4/`, `AutoMath/RechtRe5/`, `AutoMath/WeakVar77/`, `AutoMath/RechtRe6/`, `AutoMath/RechtRe7/`, or `AutoMath/RechtReL7Core/`!
2. **DO NOT** write any files to `C:`.
3. Write standalone exact verification scripts (zero shortcuts; exact `Fraction` / `sympy` arithmetic wherever claimed exact).

---

## Mission 1 — Hostile Exact Verification of Channel 16 (`workspace/duet_weak_var_k2_large_n_report.md`)
Independently verify every mathematical claim of Channel 16 in `src/wv_k2_refute_verify.py`:
1. **Exact Rational Counterexamples for `weak-variance-conj` at $k = 2$**:
   - Explicitly construct the $n = 100$ ($d = 81$) and $n = 52$ ($d = 51$) families, AND check whether we can construct **100% EXACT RATIONAL matrices** (avoiding any $\sqrt{s}$ or $\sqrt{10}$ — e.g., rationalizing $s$, $x$, $q$, or constructing rational $A_b$ via rational simplex / Gram reduction, checking $A_b \succeq 0$ by exact `Fraction` $LDL^T$ and exact $T, Q, W$ eigenvalues!).
   - Verify the closed-form proof that $k = 2$ fails for **ALL $n \ge 52$** (`N = 2, m = n - 2, x = 1/m, p = θ n, q -> 0`).
   - Independently check the perturbative $n = 50, 51$ construction (Section 0.4) with explicit finite-$\varepsilon$ PSD matrices! Does an explicit PSD counterexample exist at $n = 50$ and $n = 51$?
   - Independently verify the **rank-1** counterexample at $n = 2056$ (Section 0.5)!
2. **Narrow / Close the Remaining Window $29 \le n \le 49$** (`src/wv_k2_window_probe.py`, timebox ~5 min):
   - Implement Channel 16's 3×3 $S_m$-equivariant optimizer (Part 3.C) and scan $n = 49$ down to $29$ (with $N = 1, 2, 3, 4$, high-precision polishing) to see how low the refutation threshold actually goes! (Can we push the failure below $50$, e.g., down to $40$ or $35$ or $31$?)
   - Also test Channel 16's **Theorem L** GNS extraction on the loose Level-3 SDP at $n = 29, 30, 40, 60$ and check **Level 3 + Lemma K cut** (`P <= sqrt((sqrt(n+1)+1)/2) I` — verify the exact constant in Lemma K first!) at $n = 29, 30, 35, 40$!
   - Also run Level 4 at $n = 29, 31, 35, 40$ (timebox 2 min) to see where Level 4 stays tight!
3. **Hostile Audit of Lemma K and Theorem C ($1 - \rho_n = \Theta(n^{-3/2})$)**:
   - Check every single algebraic inequality in Channel 16's proof of Lemma K (including the convexity reduction $(8u^2 + 12u + 3)^2 - 64u(1+u)^3 = 8u + 9$ — verify exact sign/factor in SymPy!) and Theorem C (both upper bound on $\rho_n$ and lower bound via $m = N = r^2$, $n = 2r^2$)! Confirm whether the proof is 100% airtight or has any constant/factor slip!

## Mission 2 — Hostile Exact Verification of Channel 17 (`workspace/duet_m8_and_audit_report.md`)
Write `src/m8_ch17_verify.py` to verify from scratch:
1. **The $S^{(n-2,2)}$ Upper-Side Family & $3/(2\pi^2)$ Theorem**:
   - Verify $\sum_{i=1}^n A_i = n I$, exact PSD conditions (`(n-1)κ^2 <= 1 + β(n-2)` and `ε^2 (n-1)/(n-2) <= 1 - β`), and the 3-term transfer recurrence `(c', s', t')` symbolically AND by direct dense matrix multiplication at `(6,6), (7,7), (7,8), (8,8), (8,9), (8,10)`!
   - Verify the exact rational values: `(8,9)` $\beta=0 \implies 65/64$, `(8,9)` $\beta=1/5 \implies 222973/156250$, `(8,10)` $\beta=1/5 \implies 30926416/26796875$, AND verify Channel 17's pure-$\mathbb{Q}$ `(8, 9)` witness on $\mathbb{Q}^9 \oplus \mathbb{Q}^{36}$!
   - Check every line of the proof of the general theorem: for $m \ge 5, n \ge m$ and $n < \frac{3}{1 - \cos(2\pi/m)}$, $W_{m,n} \preceq I$ fails, hence $n_0^+(m) \ge \lceil 3/(1 - \cos(2\pi/m)) \rceil > \frac{3}{2\pi^2} m^2$ for every $m \ge 7$! (Check $m = 5, 6, 7, 8, 9, 10, 12, 20$ explicitly!)
2. **Settle `n_0^+(5) = 5` (`W_{5,5} <= I`) in Our Own Verified Record!** (`src/m5_n5_upper_cert.py`, ~10 seconds):
   - Run the L5 $S_5$-reduced SDP at $n = 5$ upper side (81 Gram entries, 51 equalities, factoring out the forced uniform-point kernel $A_i = I$!).
   - If it gives `sup(+W_{5,5}) = 1.0`, extract and verify in **EXACT `Fraction` arithmetic** an exact rational certificate (`workspace/m5_n5_upper_cert.json`) proving $W_{5,5} \preceq I$ in every dimension (zero residual on all length-$\le 5$ orbits, exact positive $LDL^T$ pivots after kernel pinning!), closing the sole `"5 or 6"` gap in Table 1!
3. **Quick 2-Minute `m = 8` Pruned-L9 Calibration Check** (strictly timeboxed — do NOT spend more than 3 minutes!):
   - Quick test of Channel 17's suggestion: on `m = 6`, check whether pruned L7 (`all <= 2 plus abc`, largest block `15`) still certifies `(6, 8)` lower and `(6, 7)` upper. Report the result cleanly so we know whether pruned L9 (`P0`/`P1`) is worth attempting for `m = 8` later!

---

## Required Outputs
1. `src/wv_k2_refute_verify.py`, `src/wv_k2_window_probe.py`, `src/m8_ch17_verify.py`, `src/m5_n5_upper_cert.py`.
2. `workspace/step16_verdict.json` and `workspace/step16_report.md` summarizing every verified result, exact rational witness, window update for `k = 2`, `W_{5,5} <= I` status, and any slips caught in Channel 16 or Channel 17!
