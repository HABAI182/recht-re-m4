# Step 5B - Hostile referee report, round 1 (m = 5)

**Verdict: PASS. No blocking issue.**

Verifier: `src/m5_referee_r1_verify.py`, log `workspace/logs/m5_referee_r1_verify.log` (46 checks, 0 failures, about 15 s, six concurrent parts, one BLAS thread each). It imports no project code. No `src/m5_*.py` script or its log was opened, run or imported.

Inputs read: `CLAUDE.md`, `m5_blueprint.md`, `m5_certificate_exact.json`, `m5_ldlt_exact.json`, and the three Lean files named in check 5. The tail of `dead_ends.md` and the head of `referee_r2_verdict.json` were displayed after all checks had passed; nothing below relies on them.

## What is proved

- For all integers n >= 6, all d >= 1 and all complex Hermitian PSD A_1..A_n: ||S_5(A) / (n(n-1)(n-2)(n-3)(n-4))|| <= ||((A_1+...+A_n)/n)^5||.
- For n = 5 this is false for every d >= 2.

Scope of the negative side: the witness has d = 2, and zero padding gives every d >= 2. For d = 1 the inequality is the scalar Maclaurin inequality and holds at n = 5. "Fails at n = 5" must therefore be read as "fails for some d". For n < 5 there are no distinct 5-tuples and the left side is 0/0, so the statement needs n >= 5.

## 1. Counterexample at n = 5: confirmed exactly

All in integer pairs (Gaussian integers); no floating point enters the proof.

- Each A_i = v_i v_i^* is Hermitian with determinant 0 and positive diagonal. The sum is exactly 46 I.
- The literal sum over 120 permutations is S_5 = [[-7615392, -311296-289376i], [-311296+289376i, -7700128]]. It is Hermitian and equals the blueprint matrix.
- Eigenvalues: -7657760 +- 32 sqrt(178162809). Both are negative, so ||S_5|| = 7657760 + 32 sqrt(178162809).
- Strict inequality: with R = 120 (46/5)^5 = 24715557120/3125, the claim ||S_5|| > R is equivalent to 729754865664 > (2R + tr S_5)^2 = 98610349066031104/390625 (about 2.52e11). This holds.
- Violation ratio: (7657760 + 32 sqrt(178162809)) / R = 1.0222418332..., bracketed by rationals of width below 1e-12. The blueprint value 1.022242 is right.

**Simpler witness for Lean.** With u = (i, 1): |u|^2 = 2 and u^* S_5 u = -15894272. Hence ||S_5|| >= 7947136 > R, because 7947136 * 3125 = 24834800000 > 24715557120. This avoids eigenvalues and square roots and gives ratio 1.004825.

## 2. Identity for all n >= 6: confirmed by three separate methods

| method | range | result |
|---|---|---|
| literal expansion in the free *-algebra, A_0 = 1 - sum A_i, `Fraction` coefficients, quadruples enumerated one by one | n = 6, 7, 8, both signs | equal on every word |
| symbolic in n over Q(n), all 76 patterns of length <= 5, no reversal reduction | all n | equal, both signs |
| dual algorithm (coefficients read off by splitting each word at its middle letter) at integers | n = 6..37 | equal, both signs |

- Interpolation is rigorous. All denominators divide an explicit Delta(n), and residual * Delta has degree at most 28. It vanishes at 32 integers, so it is zero.
- Normalisation: c = n(n-1)(n-2)(n-3)(n-4)/n^5 = (n-1)(n-2)(n-3)(n-4)/n^4, equal to 5/54, 360/2401, 105/512 at n = 6, 7, 8.
- Poles: Gram entries have poles only at n in {0, 1, 2, 3}. The weights 1/(N-1) and 1/(N)_4 add only n = 4 (from k >= 1). Nothing vanishes for real n >= 6.
- At n = 6 and k >= 1, N = 5, so there are 120 distinct quadruples and the `sym2` term is present.
- Negative controls all fire: 36 of 36 tested perturbations of one Gram entry by 1e-6, both sign flips, and the missing adjoint. The symbolic and dual codes have their own controls.
- The identity also holds at n = 5. Only positivity fails there, which is what the counterexample requires.

## 3. Exact LDL^T: positive for all real n >= 6

- All 12 blocks were factored from scratch over Q(n) at **full size**. P L D L^T P^T = G holds exactly.
- 29 pivots are nonzero. In s = n - 6 every numerator and every denominator has only nonnegative coefficients and a positive constant term. **No pivot has mixed signs, so no SOS certificate is needed.**
- 3 pivots are identically zero, in the last position: U:A1_triv (index 0), U:A1_std (index 4), L:A1_std (index 4). The three stated kernel vectors are exact.
- All denominators of G, L and D pass the same coefficient test.
- The submitted D, L and leading minors agree with the recomputed ones entry by entry (minors up to a positive factor).
- Control: at n = 5 the L certificate has an exact negative 2x2 principal minor, for example A1_std rows (0, 1): -29177/320.

`m5_ldlt_exact.json` was rewritten and re-verified after reading it back from disk. The keys `types`, `pd_index`, `kernel`, `D`, `L` keep their meaning. New keys: `perm`, `D_full`, `L_full`, integer coefficient lists of pivots in s, degrees. The key `minor_numerators_in_s=n-6` was dropped, and `positivity` now holds a sentence per pivot. The submitted file is kept as `workspace/logs/m5_ldlt_exact_step5_original.json`.

## 4. Reduction to the operator norm: airtight

1. *S_5 is self-adjoint.* (A_a A_b A_c A_d A_e)^* = A_e A_d A_c A_b A_a, and reversal is an involution on injective 5-tuples.
2. *Positivity of the right side.* G = sum_r d_r l_r l_r^T with real l_r and d_r >= 0 gives sum_ij G_ij e_i^* A_k e_j = sum_r d_r g_r^* A_k g_r with g_r = sum_i (l_r)_i e_i. Each term is >= 0 because A_k >= 0, including A_0 = I - sum A_i >= 0. The same holds for each x in the standard block and each quadruple in the `sym2` block.
3. *Two-sided bound.* U5 and L5 give -c I <= S_5 <= c I when sum A_i <= I. For self-adjoint S this is equivalent to ||S|| <= c.
4. *Scaling.* Let P = sum A_i and p = ||P||. If p > 0, put B_i = A_i/p. Then 0 <= sum B_i <= I, and S_5 is homogeneous of degree 5, so ||S_5(A)|| <= c p^5. Dividing by the falling factorial gives ||S_5(A)/(n)_5|| <= p^5/n^5.
5. *Fifth power.* ||P^5|| = ||P||^5 for self-adjoint P, so p^5/n^5 = ||(P/n)^5||.
6. *Zero case.* If P = 0 then 0 <= A_i <= P = 0, so each A_i = 0 and S_5 = 0.

Steps 1-6 use only C*-algebra facts, so the result holds in every unital C*-algebra. In a non-unital one, pass to the unitization.

**Fifth power in Lean.** 5 is not a power of 2, but this is a one-liner. `workspace/scratch/m5_referee_norm_pow.lean` compiles (exit 0; axioms `propext`, `Classical.choice`, `Quot.sound` only) with:

- `CFC.norm_pow (𝕜 := ℝ) (p := IsSelfAdjoint) P 5 (by norm_num) hP`, checked for `[CStarAlgebra E]` and for `Matrix (Fin d) (Fin d) ℂ` with the L2 operator norm. It needs the import `Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic` for the instance.
- An elementary fallback: `IsSelfAdjoint.norm_pow_two_pow 3` gives ||P||^8 = ||P^8|| <= ||P^5|| ||P||^3.

A search of `Mathlib/Analysis` found no lemma named `IsSelfAdjoint.norm_pow`.

**Numerical test.** 120 random complex tuples, n in {6, 7, 8, 10, 12}, d in {1, 2, 3, 5}, full rank and rank one, with A_0 > 0, A_0 singular and A_0 = 0. Largest identity error 6.7e-16. Smallest eigenvalue of any LDL^T summand -1.5e-15. The norm inequality held each time. Random tuples stay far from the extremum, so this tests the formulas, not sharpness. A_i = I/n gives 0 = 0 in U5, so the constant c is sharp.

## 5. Lean 4 reuse

| file | reuse for `RechtRe5` |
|---|---|
| `Blocks.lean` | **Directly, by import.** `blockA_eq` and `blockM_eq` are stated for an arbitrary `c : Cert` and `N` with `4 ≤ N`. Nothing depends on m = 4 values. |
| `Certificate.lean` | Reuse the structure `Cert` and `G`, `H`, `T`, `S`. Only new `certU`, `certL` are needed. |
| `SumIdentities.lean` | `quad_centered`, `pair_projection`, `pair_sum`, `mid_sum*` apply unchanged. `distinct_expand` holds for any `F`. `distinct_sum` and `sum_embedding` are specific to `Fin 4` and need 5-index counterparts. |

**Weights of the pair term.** The Lean form uses projected ordered pairs, not quadruples. The two agree with r = 4q/(N(N-3)) (checked literally for N = 5, 6, 7). So:

| | r0 (N = n) | r1 (N = n-1) |
|---|---|---|
| U | 4(n^2-11n+33)/(n(n-3)) | (7n^2-85n+264)/(2(n-3)) |
| L | 2(2n^2-18n+41)/(n(n-3)) | (9n^2-75n+164)/(2(n-3)) |

**New work.**

- Length-4 words now have target 0. Length-5 words need, for each k, -eps D_k with D_k the sum of A_a A_b A_k A_c A_d over distinct a, b, c, d different from k. This splits by k because every left and right word has length at most 2, so the middle letter is always A_k.
- Suggested route for D_k: put B = `Function.update A k 0` and apply `distinct_expand` to F i j k' l = B i * B j * A k * B k' * B l. Terms with an index equal to k vanish, so no separate inclusion-exclusion over `univ.erase k` is needed.
- The reindexing sum over `Fin 5 ↪ Fin n` = sum_k D_k is new.

**Pivot degrees (numerator, denominator) in s.**

| block | U | L |
|---|---|---|
| A0_triv | (4,4) (6,6) | (4,4) (0,0) |
| A0_std | (2,1) (10,9) | (1,0) (3,2) |
| A0_sym2 | (2,0) | (2,0) |
| A1_triv | (3,2) (6,5) (17,16) (20,19), zero | (4,3) (1,0) (6,5) (13,12) (17,16) |
| A1_std | (4,2) (11,9) (17,15) (21,19), zero | (3,1) (5,3) (10,8) (15,13), zero |
| A1_sym2 | (4,1) | (4,1) |

The largest pivot coefficients have 17 digits. Pivot signs are easy: substitute n = s + 6 and use `positivity`. The costly part is checking G = L D L^T with `field_simp; ring` at degree about 20. Eliminating one variable at a time (one Schur step per lemma) keeps the intermediate expressions smaller than one full recomposition.

## Minor notes

1. State the negative side with d >= 2 (or "for some d").
2. The blueprint says the L Gram matrices are not PSD at n = 5. The U Gram matrices are not PSD there either. This certificate therefore says nothing about U5 at n = 5; the blueprint only has floating-point evidence (sup R_+ = 1).
3. Not audited: the SDP and GPU table (Section 3), the comparison with other papers (Section 5), and any novelty claim. The blueprint itself says no literature search was done. None of this is used in the proof.
4. During this audit two faults were found in the referee script, not in the certificate: a control recomputed an expansion once per pattern and hit the time limit, and one round-trip check compared the constant 5/32 by representation instead of by value. Both were fixed, and all checks were rerun.
