# Step 24: Complete, Unified Classification of `weak-variance-conj` at `k = 2` (Audit `n = 39..49`, Decide Sole Open Integer `n = 38`, Unify Proof & Lean 4 Formalization)

You are working in `D:\AutoMath\recht_re4` with Python `D:\python\python.exe`, `clarabel` in `D:\AutoMath\recht_re4\workspace\pylibs`, RTX 5060 GPU (`cuda:0`), and Lean 4 (`v4.36.0` + Mathlib `v4.36.0`, `AUTOMATH_LEAN_MEMORY_MB=4096`).

**TIME BUDGET GUARD**: Remember tonight's power cut happens around **23:30 Beijing**. Aim to produce clean, verified, committed-ready milestones within **~35–40 minutes** (by ~23:10 Beijing) so we can run a lightweight backup push before 23:20 Beijing!

**STRICT ISOLATION RULES**:
1. **DO NOT** touch or modify ANY file inside `AutoMath/RechtRe4/`, `AutoMath/RechtRe5/`, `AutoMath/RechtRe5Upper/`, `AutoMath/RechtRe6/`, `AutoMath/RechtRe7/`, `AutoMath/RechtReL7Core/`, `AutoMath/WeakVar77/`, or `AutoMath/WeakVarK2/`!
2. **DO NOT** write any files to `C:`.

---

## Mission 1 — Independent Zero-Import Hostile Audit of `s23_k2_witness_n39..n49.json`
1. Inspect `workspace/s23_k2_witness_n39.json`..`n49.json` and read the model definition (only the mathematical specification, NOT copying verification code from `src/s23_k2_pair_verify.py`!).
2. Write a completely independent zero-import exact verifier `src/s24_k2_pair_referee.py` that:
   - Re-derives the $S_n$-equivariant ordered-pairs representation $V = \mathbb{R}\phi \oplus \mathbb{R}^{[n]_2}$ and the matrices $A_a = g_a g_a^T + \sum_c w_{ac} w_{ac}^T$ from scratch;
   - Cross-checks the symbolic $S_n$-reduced formulas for $P, Q, T, W = T - Q$ against **explicit dense matrices** at a small test $n$ (e.g., $n = 5, 6, 7$, $d = 21, 31, 43$!) in exact `Fraction` arithmetic (zero discrepancy!);
   - Verifies in exact `Fraction` arithmetic for EVERY $n \in \{39, 40, \dots, 49\}$ that:
     (a) $A_a \succeq 0$ (sum of rank-1 squares — trivial and exact!),
     (b) $\mu I - T \succeq 0$ on ALL isotypic components of $V$ (exact `Fraction` $LDL^T$ on every $S_n$-isotypic block of $T$: trivial, standard, $(n-2,2)$, $(n-2,1,1)$!),
     (c) $\langle \psi, W \psi \rangle / \|\psi\|^2 > (1 - 1/n) \mu$ strictly!

## Mission 2 — Decide the SOLE Remaining Open Integer `n = 38`!
With `2 <= n <= 37` already proved (refereed) and `n >= 39` refuted (once Mission 1 passes), **`n = 38` is the ONLY undecided integer in the entire `k = 2` conjecture!!**
Attack BOTH sides of `n = 38` ruthlessly:
1. **Counterexample side at `n = 38`**:
   - First check the ordered-pairs model ($V = \mathbb{R}\phi \oplus \mathbb{R}^{[n]_2}$) at `n = 38`: what is its exact supremum of $\lambda_{\max}(W)/\lambda_{\max}(T) - (1 - 1/38)$? (Does it stay strictly negative, or just miss `0`?)
   - Test enlarging the equivariant module at `n = 38`:
     (a) Multiple copies of `g_a` / `w_{ac}` or adding $\mathbb{R}^{[n]_1}$ explicitly (note `g_a` already has 3 components: `phi`, `a`-pairs, non-`a`-pairs — check if adding an extra invariant vector / rank-3 terms helps);
     (b) Adding **ordered triples** $S_n$-equivariant layer or a small $S_{37} \times S_1$ symmetry-broken perturbation on GPU (`float64`)!
   - If ANY counterexample breaks `n = 38`, round it immediately to an exact rational witness `workspace/s24_k2_witness_n38.json` and verify independently!
2. **Positive side at `n = 38`**:
   - Remember in Step 16, Level 3 + sharp Lemma K ($\kappa_n = (\sqrt{n}+1)/2$) gave ONLY `5e-7` excess at `n = 38`!
   - Run **Level 4 + sharp Lemma K** at `n = 38` (with clean moment scaling so `clarabel` converges to `< 1e-8`!), AND also test whether adding ONE extra valid degree-2/4/6 inequality (such as `P^2 <= kappa_n I` or a sharper second-moment / spectral cut!) makes Level 3 or Level 4 **strictly tight (`<= 37/38`) at `n = 38`**!
   - If tight at `n = 38`: IMMEDIATELY extract and verify an **exact rational certificate** `workspace/s24_k2_cert_n38.json` (zero residual on all word orbits, exact positive $LDL^T$ pivots, valid Lemma K cut)!

## Mission 3 — Clean, Unified, Minimal-Patch Proof & Lean 4 Plan for ALL `n >= n_crit`
1. **Unify the entire negative side (`n >= n_crit`, i.e., `n >= 39` or `n >= 38`) into ONE clean family** (zero separate patches for `39..49`, `50, 51`, `>= 52`!):
   - Test whether the ordered-pairs model ($V = \mathbb{R}\phi \oplus \mathbb{R}^{[n]_2}$, just 10 scalar functions of $n$!) gives a **SINGLE EXPLICIT UNIFORM RATIONAL-IN-$n$ COUNTEREXAMPLE FOR EVERY $n \ge 39$** (all $n \ge 39$ at once, with exact polynomial positivity in $s = n - 39 \ge 0$!!)!
   - Even better: check if a much **simpler/sparser** 4- or 5-parameter specialization of the ordered-pairs model works uniformly for ALL $n \ge 39$ (so its Lean 4 formalization `AutoMath/WeakVarK2All` is < 300 lines, zero `decide`, proving `∀ n d, 39 ≤ n → 1 + n*(n-1) ≤ d → ¬ WeakVarHolds n 2 d` in ONE unified proof!).
2. **If `n = 38` is decided AND a clean uniform `n >= n_crit` family is verified in exact symbolic `sympy` arithmetic**:
   - Begin (and finish if time/turns allow!) formalizing `AutoMath/WeakVarK2Sharp` (proving `∀ n d, n_crit ≤ n → d_min n ≤ d → ¬ WeakVarHolds n 2 d` cleanly in Lean 4 + Mathlib `L2Operator` with zero `sorry` and standard 3 axioms, without touching `WeakVarK2` or any other frozen module!).
   - Also examine whether the positive certificates for `3 <= n <= 37` (or `38`) have a clean unified or compact Lean 4 structure (outline in `workspace/step24_report.md`!).

---

## Required Outputs
1. `src/s24_k2_pair_referee.py` (independent zero-import exact verifier for `n = 39..49`, exiting `0` iff all pass).
2. Decision on `n = 38` (either exact rational certificate `workspace/s24_k2_cert_n38.json` OR exact rational counterexample `workspace/s24_k2_witness_n38.json`, or exact gap diagnostic).
3. Uniform symbolic-in-$n$ ordered-pairs counterexample family for ALL `n >= n_crit` (`src/s24_k2_uniform_pairs.py`, verified in `sympy`!), plus `AutoMath/WeakVarK2Sharp/` if completed within time.
4. `workspace/step24_verdict.json` and `workspace/step24_report.md`.
