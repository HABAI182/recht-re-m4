# Step 29: General-`k` Disproof of the Second Recht–Ré Inequality (`weak-variance-conj`) for ALL `k >= 2` & Exploration of `k = 3`

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\recht_re4`.
- **PARALLEL SAFETY (CRITICAL)**: Three sibling workers are running simultaneously (`step26` Lean build of `WeakVarK2Sharp`, `step27` `k=2` positive unification, `step28` `m=8` Lean prep).
  - You own ONLY `src/s29_*`, `workspace/s29_*`, `workspace/step29_*`.
  - **DO NOT run `lake` or touch any `.lean` files or `AutoMath/`!** Pure Python / symbolic math / numerical work only.
  - Cap BLAS/NumPy threads to `4` (`OMP_NUM_THREADS=4`, `OPENBLAS_NUM_THREADS=4`, `MKL_NUM_THREADS=4`).

## Big Mathematical Question
We have now completely classified the second (symmetrized) Recht–Ré inequality (`weak-variance-conj`, Conjecture 3.3 / eq. (3.2) of `arXiv:1202.4184`):
$$\left\| \frac{1}{(n)_k} \sum_{(i_1,\dots,i_k)\text{ distinct}} A_{i_k}\cdots A_{i_2} A_{i_1}^2 A_{i_2}\cdots A_{i_k} \right\| \;\stackrel{?}{\le}\; \left\| \frac{1}{n^k} \sum_{i_1,\dots,i_k \in [n]} A_{i_k}\cdots A_{i_2} A_{i_1}^2 A_{i_2}\cdots A_{i_k} \right\|$$
at **$k = 2$**: it holds for all PSD $n$-tuples in all dimensions **if and only if $n \le 38$**! (We also have exact rational failures at $(k, n) = (7, 7), (8, 8), (8, 9)$.)

**Core Goal of Step 29**: Push from "$k = 2$ + three isolated $(k,n)$ points" to a **UNIFIED GENERAL-$k$ THEOREM**:
> **Target Theorem**: Does `weak-variance-conj` **FAIL for EVERY $k \ge 2$** for all sufficiently large $n \ge N(k)$ (and/or for explicit $n = O(k^2)$ or $n = O(k)$)?

## Investigation Plan
1. **Verify Exact Definition of `WeakVarHolds n k d`**:
   - Check `AutoMath/WeakVarK2/Statement.lean` and `AutoMath/WeakVar77/Statement.lean` to confirm the exact convention (`E_wo` vs `E_wr` of $A_{i_k}\cdots A_{i_1}\cdots A_{i_k}$ or equivalently $A_{i_1}\cdots A_{i_k} A_{i_k}\cdots A_{i_1}$ — check carefully whether the inner matrix is squared or whether there are $k$ factors each side!).
   - IMPORTANT: Check `AutoMath/WeakVar77/Statement.lean` AND `AutoMath/WeakVarK2/Statement.lean` carefully! In `WeakVarK2`, $k=2$ has $W = \sum_{a\ne b} A_b A_a^2 A_b$ (degree $2k = 4$, $k$ distinct indices). In `WeakVar77`, $k=7$ has degree $2k = 14$ ($A_{i_1}\cdots A_{i_7} A_{i_7}\cdots A_{i_1}$). Verify exact match!

2. **Test the $S_n$-Equivariant / Rank-1 / `WeakVarK2` Mechanism at General $k \ge 2$**:
   - First, analyze how `AutoMath/WeakVarK2` broke $k = 2$ for ALL $n \ge 52$ in dimension $d = n - 1$ (check `AutoMath/WeakVarK2/Solution.lean`!): it uses an $S_n$-equivariant family on $\mathbb{R}^{n-1}$ (or rank-2 perturbations of a common vector $\phi$ plus orthogonal perturbations $e_a$).
   - **Key Hypothesis**: Plug a clean $S_n$-equivariant family (either the `WeakVarK2` `d = n - 1` family, the `d = n` De Sa / cyclic / star family, or the rank-2 family $A_a = g_a g_a^T + w_a w_a^T$) into `E_wo(n, k)` vs `E_wr(n, k)` for $k = 2, 3, 4, 5, 6, \dots$ and symbolically for general $k$!
   - **CRITICAL CHECK (Asymptotic Scaling in $n$ for Fixed $k$)**:
     - Remember for $k = 2$: the gap $1 - \rho_n$ had order $\Theta(n^{-3/2})$ (for `WeakVarK2`'s `d = n-1` family: `E_wo / E_wr > 1` comes from a subtle `O(1/n)` vs `O(1/n)` competition between `lambda_max(E_wr)` on `phi` vs `1^perp`!).
     - Compute the **EXACT symbolic expression** of `E_wo(n, k)` and `E_wr(n, k)` on the $S_n$-isotypic blocks of $\mathbb{R} \oplus S^{(n-1,1)}$ (only a $2 \times 2$ or $3 \times 3$ matrix transfer operator!!).
     - **STOP AND NOTICE THIS**: On $V = \mathbb{R}\phi \oplus S^{(n-1,1)}$, the with-replacement operator is simply the $k$-th power (or $k$-step transfer matrix) of a **TINY $2 \times 2$ matrix**! Even `E_wo` (without replacement) can be computed in closed form (or via a tiny $O(k)$ recurrence / finite-rank inclusion-exclusion)!
     - Does `E_wo > E_wr` happen for **EVERY $k \ge 2$** once $n \ge N(k)$? Even better: find an **explicit closed-form family** (with exact rational/symbolic parameters in $n$ and $k$) that proves `¬ WeakVarHolds n k d` for **ALL $k \ge 2$ and ALL $n \ge N(k)$** (with as small and clean an explicit $N(k)$ as possible)!

3. **Exact Threshold / Window Exploration for $k = 3$**:
   - In addition to the general-$k$ theorem, probe **$k = 3$** explicitly across small $n \in \{3, 4, 5, \dots, 60\}$:
     - What is the smallest $n$ where $k = 3$ fails? (Try $S_n$-equivariant families on $\mathbb{R}^n$, $\mathbb{R}^{n-1}$, ordered pairs, Bloch/cyclic/real-PSD numerical optimization!)
     - Remember for $k = 2$, $n_{\mathrm{crit}}(2) = 38$; for $k = 7$, $(7, 7)$ already fails! So where does $k = 3$ first fail? At $n = 3$? $n = 10$? $n = 20$? Finding $n_{\mathrm{crit}}(3)$ (or an exact rational counterexample at the smallest $n$ found) gives dramatic insight into the phase diagram of `weak-variance-conj` in the $(k, n)$ plane!

4. **Zero-Error Verification of Every Claim**:
   - Every finite-$(k, n)$ counterexample MUST be verified in exact rational arithmetic (`fractions.Fraction`) AND checked against explicit dense matrix construction at small $(k, n)$ (e.g., $k = 3, n = 4, 5$)!
   - Any general-$k$ proof MUST be written cleanly with every algebraic step checked symbolically (SymPy / exact integer arithmetic) and tested numerically across $k = 2, 3, 4, 5, 6, 8, 10, 20$!

## Deliverables
1. `src/s29_*.py` (exploration, exact symbolic derivation, and standalone exact rational verifier `src/s29_weakvar_general_k_verify.py`, exit 0)
2. Any exact rational witness JSONs in `workspace/s29_*.json`
3. Concise, factual report `workspace/step29_report.md` and `workspace/step29_verdict.json` detailing:
   - Whether a complete rigorous proof of `¬ WeakVarHolds n k d` for ALL $k \ge 2, n \ge N(k)$ was found (with exact $N(k)$, exact dimension $d(n, k)$, and whether it is Lean 4 formalizable!),
   - Best counterexample threshold found for $k = 3, 4, 5, 6$ (mapping out the $(k, n)$ phase diagram!),
   - Do NOT touch `.lean` files or run `git commit`/`git push`.
