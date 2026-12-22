# Project `recht_re4` — Step 1 Deep Dual Attack: Final Open Case ($m = 4$) of Recht–Ré Noncommutative AM–GM Conjecture

Read these files FIRST:
1. `CLAUDE.md`
2. `workspace/conjecture_contract.md`
3. `workspace/dossier.md`
4. `workspace/dead_ends.md`
5. The original Dec 2026 paper in `papers/2612.13728_src/` (`arXiv:2612.13728` by Jinze Zhao).

## Hard Rules (Non-Negotiable)
- **COMPLETE RESOLUTION TARGET**: Decide the **final open case $m = 4$** of the Recht–Ré conjecture (either an exact finite counterexample $(A_1, \dots, A_n)$ for some $n \ge 4, d \ge 2$, OR a complete proof for $n = m = 4$ and/or ALL $n \ge 4$ via NC-SOS / operator-algebraic certificate!).
- **PURE MATH + GPU + SDP/NC-SOS MICROSCOPE ONLY in Step 1**: Do **NOT** write Lean 4 code yet.
- **Process Hygiene**: Every Python script MUST have a hard wall-clock budget (`<= 90s`), set `OPENBLAS_NUM_THREADS=1`, print progress with `flush=True`, and never leave hanging multiprocessing pools.
- **Hardware Available**: **RTX 5060 Laptop GPU (8 GB VRAM, `torch 2.11.0+cu128`, `cuda:0`)** + **30-core CPU** (`scipy`, `sympy`, `numpy`). Check if `cvxpy` / `scs` / `clarabel` / `cvxopt` are installed, OR use PyTorch / SciPy / projected-gradient / ADMM / interior-point SDP directly if needed (note: you can also check installed SDP packages in 1 second).
- **Exactness Mandate**: Never claim a counterexample or SOS proof without verifying it to `< 1e-12` (and rational/exact `sympy` verification for any candidate counterexample or SOS identity!).
- **Write Deliverables BEFORE turn 35**: You MUST write `workspace/step1_proof_blueprint.md` and `workspace/step1_verdict.json` with a brutally honest ceiling assessment before running out of turns!

---

## Step 1 Mission

### Phase 1A — Read `papers/2612.13728_src/` & Verify Optimizer Power on $m = 5$
1. Read the full LaTeX source in `papers/2612.13728_src/`. Extract all relevant references/facts about $m = 4$ Recht–Ré (including whether $n = m = 4$ for $2 \times 2$ or rank-1 matrices is already known, and what exact gap remains!).
2. Build a clean, unit-tested library `src/rr_lib.py` implementing:
   - Exact $S_4(A_1, \dots, A_n)$ and $S_5(A_1, \dots, A_n)$ (verified against direct nested summation to `< 1e-14`!),
   - Fast $O(n^2)$ / $O(n)$ inclusion-exclusion evaluator for $S_4$ in PyTorch (`cuda:0`),
   - Exact upper ratio $R_+(A) = \lambda_{\max}(S_4) / (c_n \|P_1\|_{\mathrm{op}}^4)$ and lower ratio $R_-(A) = -\lambda_{\min}(S_4) / (c_n \|P_1\|_{\mathrm{op}}^4)$ (with $c_n = n(n-1)(n-2)(n-3)/n^4$).
3. **Mandatory Calibration Check**: Run our GPU optimizer on **$m = 5$, $n = 5$** FIRST to verify it **reliably discovers $R_5 > 1$** (reproducing a Lai–Lim-type counterexample for $m = 5$!). Check whether the $m = 5$ violation comes from $\lambda_{\max}(S_5)$ or $-\lambda_{\min}(S_5)$, and what dimension $d$, rank $r$, and real-vs-complex structure attains it!

### Phase 1B — Path A: Massively Parallel RTX 5060 GPU Counterexample Hunt for $m = 4$ (`src/probe_gpu_rr4.py`)
Run thorough, systematic GPU optimization on RTX 5060 (`cuda:0`, batched Adam + L-BFGS / cosine restarts, `<= 90s` per sweep, `flush=True`) maximizing **BOTH** $R_+(A)$ AND $R_-(A)$ across:
1. **$n = 4$**: $d \in \{2, 3, 4, 5, 6\}$, rank $r \in \{1, 2, d\}$, **both real symmetric and complex Hermitian PSD**!
2. **$n \in \{5, 6, 7, 8, 10, 12, 16, 24, 40\}$**: $d \in \{2, 3, 4, 5\}$, **both real symmetric and complex Hermitian PSD**, plus **rank-1 Gram-matrix parameterization** $G = V^* V \preceq I_n$!
3. **Adversarial Seeds**: Seed with perturbations of (a) the $m = 5$ counterexample matrices, (b) Jinze Zhao's `2612.13728` rank-1 $2 \times 2$ counterexample matrices, (c) equiangular tight frames (ETFs), complex roots-of-unity rank-1 sets, mutually unbiased bases (MUBs), and block-triangular / sparse PSD matrices!
4. **If ANY $(n, d)$ gives $R_+ > 1 + 10^{-7}$ or $R_- > 1 + 10^{-7}$**:
   - STOP and IMMEDIATELY polish to `1e-15`, simplify dimension/rank, round to **exact rational / algebraic PSD matrices**, and certify $A_i \succeq 0$ + violation in **exact `sympy` arithmetic**! That would be an **INSTANT COMPLETE DISPROOF** of the final open case of Recht–Ré!
5. **If $R_+, R_- \le 1$ everywhere**:
   - Record the **exact global maxima** of $R_+$ and $R_-$ for every $(n, d)$ (especially: what is $\sup R_-(A)$? Is $\sup R_-(A) < 1$ strictly, or does it approach $1$? Are there ANY non-commuting extremizers achieving $R_+(A) = 1$, or ONLY $A_1 = \dots = A_n$? Does $c_n P_1^4 - S_4 \succeq 0$ hold in **Loewner order**, or ONLY in operator norm?! Test Loewner order $c_n P_1^4 \mp S_4 \succeq 0$ directly on GPU!!).

### Phase 1C — Path B: Noncommutative SOS (NC-SOS) & Algebraic Proof Attack for $m = 4$ (`src/probe_ncsos_rr4.py`)
Assuming no counterexample is found in Phase 1B (so $m = 4$ looks TRUE!):
1. **Test Exact Operator-Order & Trace Strengthenings FIRST** (kill false strengthenings in seconds!):
   - Does **homogeneous Loewner** $c_n (A_0 + P_1)^4 \mp S_4(A_1, \dots, A_n) \succeq 0$ hold for ALL $A_0, \dots, A_n \succeq 0$? (Wait: if $A_0 = 0$, that's $c_n P_1^4 \mp S_4 \succeq 0$! Test this on GPU IMMEDIATELY!)
   - Does **trace / Schatten-$p$** $\operatorname{Tr}(S_4) \le c_n \operatorname{Tr}(P_1^4)$ hold? (Note: $\operatorname{Tr}$ is cyclic, much easier — check if it holds AND whether it gives insight!)
   - Does **slice Loewner** $S_4 \preceq c_n I$ and $-S_4 \preceq c_n I$ hold for ALL $A_i \succeq 0$ with $\sum_{i=1}^n A_i = I$ (and with $\sum_{i=1}^n A_i \preceq I$)? (By our equivalence in `dossier.md`, slice Loewner with $\sum A_i \preceq I$ IS 100% equivalent to Recht–Ré $m = 4$!)
   - Does **$S_4$ satisfy a clean symmetric decomposition** — e.g., expressing $c_n I - S_4$ (given $A_0 + \sum_{i=1}^n A_i = I$, $A_i \succeq 0$) in the **noncommutative quadratic module (NC-SOS)** generated by $\{A_0, A_1, \dots, A_n\}$?!
2. **ACTUALLY SOLVE THE $S_n$-SYMMETRIC NC-SOS SDP FOR $n = 4$ (AND GENERAL $n$!!)**:
   - Write $A_i = X_i^* X_i$ (or directly work in the quadratic module over words in $A_0, A_1, \dots, A_n$ using $\sum W^* W + \sum_i W_i^* A_i W_i + \sum_{i,j} W_{ij}^* A_i (\dots) A_j \dots$, modulo the ideal relation $A_0 + A_1 + \dots + A_n = 1$!).
   - Specifically, test **degree-4 NC-SOS** (monomial basis of words of length $\le 2$ in $\{A_0, A_1, \dots, A_n\}$, with middle weights $1$, $A_k$, and $A_k A_\ell$? Wait: $W^* A_k W$ has degree $2\deg(W)+1$ (odd!), whereas for degree 4 we need:
     - $W^* W$ with $\deg(W) \le 2$ (degree $\le 4$!),
     - $W^* A_i B W$? Careful: $A_i B$ isn't PSD, wait: **$A_i^{1/2} W^* W A_i^{1/2}$** or equivalently writing $A_i = X_i^2$ ($X_i = A_i^{1/2} = X_i^*$ Hermitian!) gives **PURE HERMITIAN SQUARES $\sum_r M_r^* M_r$** of words $M_r$ of degree $\le 4$ in $\{X_0, X_1, \dots, X_n\}$ modulo $X_0^2 + X_1^2 + \dots + X_n^2 = 1$!!
     - **STOP AND ADMIRE THAT TRICK!!**
       Setting $A_i = X_i^2$ ($X_i = X_i^*$ Hermitian) turns ALL PSD constraints $A_i \succeq 0$ into **FREE HERMITIAN VARIABLES $X_i = X_i^*$**, with ONE single relation $\sum_{i=0}^n X_i^2 = 1$!
       - Degree 4 in $A_i$ = Degree 8 in $X_i$ = squares $M^* M$ of degree-$\le 4$ words $M$ in $\{X_0, \dots, X_n\}$ (even better: **parity-restricted** to words containing only EVEN powers or matching $X_i$-parity, cutting the basis size dramatically!! Wait: every term in $S_4$ has ONLY $X_i^2$ blocks, so in $M^* M$ the ONLY words that can contribute without cancellation are words of the form $X_i X_j \dots$ where each $X_i$ appears at transitions — specifically words of the form $X_i A_j$, $X_i X_j X_k$ etc., which is TINY under $S_4$-symmetry!!).
   - Check what SDP solver is available (or solve the small $S_4$-invariant SDP via `scipy` / `torch` / interior-point / dual cutting-plane / check `pip list` for `cvxpy`/`scs`/`clarabel` — do NOT install huge packages without checking first!).
   - **Check BOTH $n = 4$ ($A_0 = 0$ first, then with $A_0 \succeq 0$) AND general-$n$ parametric $S_n$-invariant NC-SOS** (for all $n \ge 4$ at once!! Remember: any $S_n$-invariant degree-4 NC-SOS identity whose coefficients are polynomials/rationals in $n$ that stay PSD for all $n \ge 4$ proves **ALL $n \ge 4$ IN ONE SINGLE SHOT!!**).
   - **IF THE NC-SOS SDP IS FEASIBLE FOR $n = 4$ (OR ALL $n \ge 4$)**: That is a **HUGE BREAKTHROUGH** (`PROCEED_STEP2_PROOF` with high probability > 60%!!).
   - **IF THE NC-SOS SDP IS INFEASIBLE**: Extract the **DUAL Hankel/moment matrix** from the SDP dual! By the GNS construction, a finite-rank dual moment matrix literally **EXTRACTS AN EXPLICIT FINITE-DIMENSIONAL COUNTEREXAMPLE $(A_1, \dots, A_n)$** (exactly how Lai–Lim 2020 disproved $m = 5$!!)!

---

## Required Deliverables
1. Clean, verified scripts in `src/`: `rr_lib.py`, `probe_gpu_rr4.py`, `probe_ncsos_rr4.py` (with logs under `workspace/logs/`).
2. Updated `workspace/dead_ends.md`.
3. `workspace/step1_proof_blueprint.md`:
   - Summary of `arXiv:2612.13728` and calibration on $m = 5$ (confirming our optimizer finds $R_5 > 1$).
   - Complete Path A table: $\max R_+$ and $\max R_-$ across all $(n, d, r, \mathbb{R}/\mathbb{C})$ + anatomy of extremal matrices + Loewner-order test results.
   - Complete Path B NC-SOS SDP analysis: exact basis, symmetry reduction, feasibility status for (U4) and (L4) at $n = 4$ and general $n \ge 4$ (plus any exact algebraic identities proved or dual GNS counterexamples extracted!).
   - Concrete Step 2 plan (either rationalizing & proving the NC-SOS certificate for all $n$, or extracting a GNS/GPU counterexample) OR honest `STOP_LOSS_PIVOT`.
4. `workspace/step1_verdict.json` with exact schema:
   ```json
   {
     "phase": "step1",
     "verified_open_target": "Recht-Re Noncommutative AM-GM Conjecture, m = 4 (final open case)",
     "m5_calibration_passed": false,
     "counterexample_found": false,
     "max_R_plus_found": 1.0,
     "max_R_minus_found": 0.0,
     "ncsos_u4_status": "<FEASIBLE | INFEASIBLE | PARTIAL | NOT_RUN>",
     "ncsos_l4_status": "<FEASIBLE | INFEASIBLE | PARTIAL | NOT_RUN>",
     "path_a_status": "<summary>",
     "path_b_proved_lemmas": ["..."],
     "path_b_remaining_gaps": ["..."],
     "estimated_success_prob_counterexample": 0.0,
     "estimated_success_prob_full_proof": 0.0,
     "recommended_action": "COUNTEREXAMPLE_VERIFIED | PROCEED_STEP2_COUNTEREXAMPLE | PROCEED_STEP2_PROOF | STOP_LOSS_PIVOT",
     "summary": "..."
   }
   ```
