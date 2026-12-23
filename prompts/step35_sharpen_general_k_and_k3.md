# Step 35: Sharpening & Elegantly Simplifying General-`k` Theorems A & B + Narrowing the `k = 3` Window `[78, 12887]`

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\recht_re4`.
- **PARALLEL SAFETY (CRITICAL)**: Two sibling workers are running simultaneously (`step31b` finishing `k=2` positive unification, `step33` sole `lake build` owner for `UpperBoundFactor3`).
  - You own ONLY `src/s35_*`, `workspace/s35_*`, `workspace/step35_*`.
  - **DO NOT run `lake` or touch any `.lean` files inside `AutoMath/`!** Pure Python / math / staging only.
  - Cap BLAS/NumPy threads to `4`.

## Context from Steps 32 & 34 (Already Refereed PASS_WITH_REPAIR!)
Read `workspace/step34_referee_report.md` first — it contains the complete repaired proofs of:
- **Theorem A**: `weak-variance-conj` fails for EVERY $k \ge 2$ and ALL $n \ge 2^{3k^2+2k+8}$, $d \ge 2^{3k^2+2k+1} + k$.
- **Theorem B**: `weak-variance-conj` fails for EVERY $k \ge 7$ and ALL $k \le n \le 2k - 7$, $d \ge n$ (currently splits at finite table `7 <= n <= 101` [2,304 pairs] + analytic proof `n >= 102`).
- **`k = 3`**: holds `3 <= n <= 77`, fails `n >= 12888` ($d \ge 8176$).

## Three Focused High-Leverage Missions (Pure Elegance & Depth!)

### Mission 1 — Exponentially Sharpen Theorem A from $2^{O(k^2)}$ to $2^{O(k)}$ (and Keep the Proof Ultra-Clean for Lean 4!)
In Theorem A (`step34_referee_report.md` Section 1), the ONLY reason $N = 2^{3k^2+2k+1}$ has $k^2$ in the exponent is that $f_i = 2^{-(3i+2)}$ decays geometrically, making $\Pi = \prod_{i=1}^{K-1} f_i = 2^{-\Theta(k^2)}$ and $N \approx \Pi^{-2} = 2^{\Theta(k^2)}$.
- **Question**: Can we choose **constant (uniform) hop weights** $f_i = f$ (e.g., $f = 1/32$ or $1/40$ or $1/64$, or asymmetric hop vector $w = \alpha v_{i-1} \pm \beta v_i$ with $\alpha \gg \beta$ so backward drift $T(i, i-1)$ or diagonal $T(i, i)$ stays tiny!) so that:
  1. $\Pi = f^{K-1} = C^{-k}$ (single-exponential!),
  2. The tridiagonal walk bound $z_j(i)$ still keeps $\|\Phi^k(I)|_V\| < 1$ cleanly,
  3. Therefore $N = O(C^{2k}) = 2^{O(k)}$ and $n_0(k) \le 2^{O(k)}$ (or even smaller!)?
- Even more: check whether the proof becomes **EVEN SHORTER AND SIMPLER** for Lean 4 formalization when $f_i = f$ is constant!
- Verify EVERY estimate of any sharpened Theorem A with an exact zero-import script `src/s35_thmA_sharp_verify.py` (exact for $k = 2..30$ + complete airtight all-$k$ proof + end-to-end rational evaluation for $k = 2..6$!).

### Mission 2 — Shrink Theorem B's Finite Cutoff from `n >= 102` Down to Minimal `n_cut` (Lean 4 Elegance!)
In Theorem B (`step34_referee_report.md` Section 2), the analytic proof currently starts at `n >= 102`, requiring a 2,304-pair finite $\mathbb{Q}(\sqrt{2})$ table for `7 <= n <= 101`.
- Why did Step 32/34 start at `n = 102`? Because of a coarse bound `l-/l+ < 3/4` and `e^(-sqrt2)/(2 disc)`.
- **Goal**: Tighten the analytic proof of Theorem B so it holds from as small an `n_cut` as possible (ideally `n >= 20` or `n >= 15` or even `n >= 10`!), shrinking the finite $\mathbb{Q}(\sqrt{2})$ case check from 2,304 pairs down to `< 100` pairs (or `< 30` pairs!) so **`AutoMath/WeakVarSmallBand`** will be a tiny, jewel-like ~250-line Lean 4 proof!
- Also check whether Theorem B's upper edge `n <= 2k - 7` can be sharpened cleanly (notice Step 32 noted exact failure up to `n = 68` at `k = 32`, i.e., `n ~ 2.12 k` or `n <= c * k - O(1)` — check the EXACT asymptotic slope of `N_k > 1` as $n, k \to \infty$ with $n/k \to \gamma$!! What is the exact critical slope $\gamma_*$ where `q(alpha_k, C_k) = q(1, 0)`?! Deriving the exact slope $\gamma_* > 2$ turns `k <= n <= 2k - 7` into an even stronger theorem!).

### Mission 3 — Narrow the `k = 3` Open Window `[78, 12887]` (Both Sides!)
1. **Negative side (`n < 12888`)**: Can a richer $S_n$-equivariant / ordered-pairs / multi-hop family (like what dropped $k = 2$ from `77` to `39`) break `weak-variance-conj` at $k = 3$ for much smaller $n$ (say $n < 5000$ or $n < 1000$)? If you find a strictly smaller failing $n$ for $k = 3$ (or $k = 4, 5, 6$), produce an **exact pure-rational witness** verified by a standalone zero-import script!
2. **Positive side (`n > 77`)**: Can a `k = 3` operator norm cut (analogous to Lemma K for `k = 2`: bounding `lambda_max(P)` or `lambda_max(T)` in terms of `lambda_max(R)`, where `R = sum A_c A_b A_a^2 A_b A_c`) push the Level-4 SDP positive threshold for `k = 3` strictly above `n = 77`? Test and report exact findings (proving any new operator cut cleanly if it helps!).

## Deliverables
1. `src/s35_*.py` (including standalone exact verifiers, all exit 0)
2. Any sharpened rational witness JSONs in `workspace/s35_*.json`
3. Concise, sober, factual report `workspace/step35_report.md` and `workspace/step35_verdict.json`. Do NOT touch `AutoMath/` or run `git commit`/`git push`.
