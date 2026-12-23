# Step 32: Complete General-`k` Theory & Phase Diagram for `weak-variance-conj` (`k >= 2`)

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\recht_re4`.
- **PARALLEL SAFETY (CRITICAL)**: Sibling workers are running simultaneously (`step30` owns `lake build` for `RechtRe8`, `step31` unifies `k=2` positive side).
  - You own ONLY `src/s32_*`, `workspace/s32_*`, `workspace/step32_*`.
  - **DO NOT run `lake` or touch any `.lean` files or `AutoMath/`!**
  - Cap CPU BLAS threads to `4` (`OMP_NUM_THREADS=4`, `OPENBLAS_NUM_THREADS=4`); RTX 5060 GPU is all yours if PyTorch helps!

## Existing Assets (Read First — Do NOT Redo!)
Step 29 already ran substantial exploration in `src/s29_*.py` (`s29_band.py`, `s29_cont.py`, `s29_opt_free.py`, `s29_orbit.py`, `s29_second_order.py`, `s29_theorem_struct.py`, `s29_types.py`) and saved checkpoints/logs in `workspace/s29_scratch/`.
**First step**: Inspect all `src/s29_*.py` files and `workspace/s29_scratch/*.log` so you immediately pick up every structural discovery Step 29 made!

## Mission
We know `weak-variance-conj` holds at $k = 2$ iff $n \le 38$, and fails at $(7,7), (8,8), (8,9)$. Now push to the **deepest, cleanest general-$k$ results** possible:

1. **Goal A — General-$k$ Disproof Theorem (for ALL $k \ge 2$ or ALL $k \ge k_0$)**:
   - Investigate the structural mechanism uncovered in `src/s29_theorem_struct.py` / `s29_band.py` / `s29_second_order.py` / `s29_types.py`!
   - Can we **rigorously prove** that `weak-variance-conj` FAILS for **EVERY $k \ge 2$** once $n \ge N(k)$ (or for an explicit $(k, n)$ family)?
   - Check carefully:
     - Does `k = 3, 4, 5, 6` fail for large $n$? What is the exact asymptotic mechanism as $n \to \infty$ for fixed $k$?
     - If $k = 3$ (or general $k$) fails for large $n$, derive an **explicit closed-form / symbolic family** with exact algebraic proof (verified symbolically and via exact rational/integer arithmetic across $k = 2, 3, 4, 5, 6, 8, 10$)!
     - Conversely, if numerical/second-order analysis reveals an unexpected phenomenon (e.g., a sharp structural shift between $k = 2$ and $k = 3$, or failure already at small $n$ for $k = 3, 4, 5, 6$), document the exact mathematical evidence rigorously — never overclaim!

2. **Goal B — Exact Rational Counterexamples & Phase Boundary for $k = 3, 4, 5, 6$**:
   - For each $k \in \{3, 4, 5, 6\}$, find the **smallest $n$** where `weak-variance-conj` fails (with an **exact pure-rational / pure-integer PSD counterexample** verified by a standalone zero-import exact rational script `src/s32_weakvar_k_verify.py` checking BOTH the reduced formula AND explicit dense matrix evaluation at small $(k, n)$!).
   - For $k = 3$ in particular, map out where the threshold $n_{\mathrm{crit}}(3)$ sits (e.g., test $n = 3, 4, 5, 6, \dots$ on both negative side and positive SDP side if feasible, to see how $n_{\mathrm{crit}}(k)$ behaves as $k$ grows from $k = 2 \to 3 \to 4 \to 5 \to 6 \to 7$!).

## Verification Standards
- Every claimed finite-$(k, n)$ counterexample MUST be exact `fractions.Fraction` / `int`, verified by a standalone zero-import script `src/s32_weakvar_k_verify.py` (with explicit dense matrix cross-check + negative controls).
- Any general-$k$ theorem MUST have a complete, gap-free mathematical proof checked symbolically and numerically across many $(k, n)$ values, and clearly state the exact dimension $d(n, k)$ and threshold $N(k)$.

## Deliverables
1. `src/s32_*.py` including `src/s32_weakvar_k_verify.py` (executed, exit 0)
2. Exact rational witness JSONs in `workspace/s32_*.json`
3. Concise, sober, factual report `workspace/step32_report.md` and `workspace/step32_verdict.json`. Do NOT touch `AutoMath/` or run `git commit`/`git push`.
