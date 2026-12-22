# Project `recht_re4` — Step 5 Deep Attack: Exact Threshold of Recht–Ré First Inequality for $m = 5$ ($n \in \{6, \dots, 17\}$ & Uniform All-$n \ge 6$)

The $m = 4$ Recht–Ré first inequality (`bias-conj`) is now **COMPLETELY PROVED & LEAN 4 KERNEL-VERIFIED** for ALL $n \ge 4$!
Now we immediately attack the **NEXT EXACT FRONTIER**: the Recht–Ré first inequality for **product length $m = 5$**:
$$\left\|\frac{1}{n(n-1)(n-2)(n-3)(n-4)} \sum_{\substack{i_1, i_2, i_3, i_4, i_5 \in \mathrm{Fin}\,n \\ \text{pairwise distinct}}} A_{i_1} A_{i_2} A_{i_3} A_{i_4} A_{i_5}\right\|_{\mathrm{op}} \le \left\|\left(\frac{1}{n}\sum_{i=1}^n A_i\right)^5\right\|_{\mathrm{op}}.$$

## Verified Landscape as of Dec 2026
- **$n = 5$**: **FALSE!** (Lai–Lim ICML 2020 `arXiv:2006.01510`; our own Step 1 calibration confirmed SDP optimum `1.2054062` on the lower side `-λ_min`, GPU found `1.20336`).
- **$n \ge 18$**: **PROVED!** (Yimin Zhong, Oct 2026, `arXiv:2610.04874`, $n \ge 2\lceil m/2 \rceil^2 = 18$; check exact hypotheses in `papers/2610.04874_src/mainV1.tex`!).
- **$n \in \{6, 7, \dots, 17\}$**: **OPEN!** AND look at our Step 1 preliminary SDP preview (`step1_proof_blueprint.md` §3):
  > *"For $m = 5$ and $n = 6, 7, 8$ the lower ratio is `0.93498`, `0.79138`, `0.70311` (no violation)."*
- **CONJECTURE TO DECIDE**: Does the $m = 5$ Recht–Ré first inequality hold for **EVERY $n \ge 6$** (making $n = 5$ the **UNIQUE** counterexample for $m = 5$!!)?!

## Hard Rules (Non-Negotiable)
- **NEVER modify `AutoMath/RechtRe4/*`** (`m = 4` is FROZEN & VERIFIED!). Keep ALL $m = 5$ scripts in `src/m5_*.py` and ALL $m = 5$ workspace outputs in `workspace/m5_*.{md,json}` (and logs in `workspace/logs/m5_*.log`).
- **PURE MATH + GPU + NC-SOS SDP FIRST**: Do **NOT** write Lean 4 code yet. We need either:
  - **Outcome A (Unified All-$n \ge 6$ Proof!)**: Explicit **exact rational-in-$n$ $S_n$-symmetric NC-SOS certificates** (for BOTH upper `c_{5,n} I - S_5` and lower `c_{5,n} I + S_5` on $\sum_{i=1}^n A_i \preceq I$, $A_i \succeq 0$) covering **ALL $n \ge 6$** (or at least exact rational NC-SOS certificates for EVERY single $n \in \{6, 7, \dots, 17\}$, which together with Zhong `2610.04874` closes $m = 5$ for all $n \ge 6$, though a **SINGLE rational-in-$n$ certificate for all $n \ge 6$** is 10× stronger and completely self-contained without needing Zhong's paper!!); OR
  - **Outcome B (Sharp Counterexample)**: If ANY $n \in \{6, \dots, 17\}$ violates the inequality (upper OR lower side!), find exact rational/algebraic PSD matrices certifying violation!
- **Process Hygiene**: Every Python script MUST have a hard wall-clock budget (`<= 90s`), set `OPENBLAS_NUM_THREADS=1`, print with `flush=True`, and never hang.
- **Note on Degree-5 NC-SOS Structure**:
  - Notice $S_5(A_1, \dots, A_n) = \sum_{\text{distinct } i_1..i_5} A_{i_1} A_{i_2} A_{i_3} A_{i_4} A_{i_5}$ is STILL **HERMITIAN** ($S_5^* = S_5$ by tuple reversal!) and has **ODD DEGREE 5**!
  - In the free $*$-algebra with $A_0 + \sum_{i=1}^n A_i = 1$, a weighted quadratic module term $g^* A_k g$ with $\deg(g) \le 2$ has degree $2\deg(g) + 1 \le 5$ — **THE EXACT SAME DEGREE-2 MULTIPLIER BASIS WE ALREADY USED FOR $m = 4$!!**
  - **STOP AND VERIFY THAT!!**
    - Because $\deg(g) \le 2 \implies \deg(g^* A_k g) \le 5$, the **EXACT SAME $S_n$-SYMMETRIC NC-SOS BASIS** (`triv`, `std`, `sym2`, plus check if `alt` / 3-row Young tableaux or plain squares $h^* h$ of degree $\le 2$ are needed!) ALREADY reaches degree 5!
    - Look at our Step 1 blueprint: Opus 5.6 ALREADY ran the $m = 5$ SDP at $n = 5, 6, 7, 8$ in seconds! That means the $S_n$-symmetric degree-5 NC-SOS SDP is **ALREADY FEASIBLE AT $n = 6, 7, 8$**!!

## Step 5 Mission
1. **Complete Exact SDP Landscape for $m = 5$, $n \in \{5, 6, 7, \dots, 20, 100, 1000\}$ (`src/m5_sdp_landscape.py`)**:
   - Compute BOTH upper (`sup R_+`) and lower (`sup R_-`) SDP optima across $n \in \{5, 6, 7, 8, 9, 10, 11, 12, 14, 17, 18, 25, 100, 1000\}$!
   - Confirm whether `sup R_+ == 1` and `sup R_- < 1` for EVERY $n \ge 6$! (Check specifically if there is ANY hidden violation on `R_+` at $n \ge 6$!)
   - Cross-check with RTX 5060 GPU search (`src/m5_gpu_check.py`) at $n = 6, 7$ to verify tight numerical agreement with the SDP optima.
2. **Construct Exact Rational-in-$n$ NC-SOS Certificates for ALL $n \ge 6$ (`src/m5_cert.py` + `src/m5_verify_cert.py`)**:
   - First check the minimal sparse word basis (greedy basis elimination, just like our 16-word breakthrough for $m = 4$!) where BOTH `(U5)` and `(L5)` remain strictly feasible at $n = 6$ AND for large $n$!
   - Check the exact $S_n$-invariant rational-in-$n$ parameterization (Laurent/rational ansatz in $n$ solved across grid points $n = 6, 7, \dots, 10^5$, rounded to exact `Fraction`s / `sympy.Rational`!).
   - **Verify BOTH (U5) and (L5) in 100% EXACT ARITHMETIC (`sympy` / `Fraction`, NO floating point!)**:
     1. Exact symbolic-in-$n$ identity across ALL $S_n$-orbits of words of length $\le 5$ (and exact brute-force free $*$-algebra expansion at $n = 6, 7$)!
     2. Exact $LDL^T$ / minor positivity for **ALL real $n \ge 6$** (parameterized in $s = n - 6 \ge 0$)!
     3. Numerical complex Hermitian matrix spot-check (`err < 1e-13`)!
   - **Fallback**: If a single uniform rational-in-$n$ certificate for ALL $n \ge 6$ turns out to have high degree or complexity, check (a) whether a uniform certificate works for all $n \ge 7$ + a dedicated exact rational certificate for $n = 6$ (handling $n = 6$ cleanly!), OR (b) exact rational certificates for all $n \in \{6, \dots, 17\}$ (explicitly assessing how cleanly it formalizes in Lean 4!).
3. **Deliverables (MANDATORY)**:
   - `workspace/m5_certificate_exact.json` (if found) + `workspace/m5_ldlt_exact.json` (if PSD certified).
   - `workspace/m5_blueprint.md` (full landscape table for $n = 5..1000$, exact certificate status, exact comparison with Zhong `arXiv:2610.04874`, Lean 4 formalization effort estimate, and honest ceiling verdict).
   - `workspace/m5_verdict.json`:
     ```json
     {
       "phase": "step5_m5_threshold",
       "verified_open_target": "Recht-Re first inequality (bias-conj), m = 5, exact threshold n >= 6",
       "m5_n5_false_confirmed": true,
       "all_n_ge_6_sdp_feasible": true,
       "exact_rational_cert_found": false,
       "cert_scope": "all n >= 6 | n in 6..17 | partial | none",
       "estimated_success_prob_lean4": 0.0,
       "recommended_action": "PROCEED_M5_REFEREE_AND_LEAN | PROCEED_M5_STEP2 | STOP_LOSS_TRY_WEAK_VARIANCE | STOP_LOSS_PIVOT_MDO",
       "summary": "..."
     }
     ```
