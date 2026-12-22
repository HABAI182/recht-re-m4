# Referee round 2: m = 6, rational counterexamples, and k = 2 for n = 3..28

**Verdict: PASS.** I found no error in any mathematical claim in scope. There are two documentation defects (section 4).

Verifier: `src/m6_referee_r2_verify.py`, 83 of 83 checks pass, exit code 0, 22 s. It uses the standard library and numpy only, and shares no code with the generator, the earlier verifiers or round 1. Full data: `m6_referee_r2_verdict.json`.

## 1. The proof for m = 6

W is the normalised sum over distinct 6-tuples, n^6/(n)_6 S_6(A).

**Step 1, reduction.** Let P = sum A_i. If P = 0, every A_i is 0 and both sides are 0. Otherwise divide each A_i by ||P||; both sides have degree 6, so the claim becomes ||W|| <= 1 for A_i >= 0, sum A_i <= I. Reversing a tuple permutes the sum, so W* = W, and ||W|| <= 1 is the same as -I <= W <= I. Put A_0 = I - sum A_i >= 0.

**Step 2, identity.** With K_0, K_1 from the certificate files,

    I +- W = sum_{u,v} K_0(u,v) u* A_0 v + sum_k sum_{u,v} K_1^(k)(u,v) u* A_k v,

where u, v run over words of length at most 3 and K_1^(k) is K_1 with the marked letter k. All 1156 word patterns of length at most 7 cancel exactly as polynomials in 1/n, on both sides.

**Step 3, from kernels to operators.** Fix n. If the real symmetric matrix K is PSD, its LDL^T factorisation gives K = sum_r c_r y_r y_r^T with c_r >= 0. Put h_r = sum_v y_r(v) v, a matrix for any choice of the A_i. Expanding the product gives

    sum_{u,v} K(u,v) u* X v = sum_r c_r h_r* X h_r,

and <h_r* X h_r z, z> = <X h_r z, h_r z> >= 0 for every vector z if X >= 0. The sum is finite, and neither n nor d enters. Take X = A_0 and X = A_k. The expansion was also checked exactly in the free algebra on a 13-word piece of K_0.

**Step 4, K_0 >= 0 and K_1 >= 0 for all n.** Section 2.

Concrete test: random complex PSD tuples, d = 2, 3, 4, all tuples summed directly, sum A_i touching I or strictly below it. For L at n = 8, 9, 10 and U at n = 7, 8, 9, 10 the largest error is 1.8e-13, and every term on the right is PSD.

## 2. Positivity of the kernels

**Blocks.** They were rebuilt from Young projectors, as a trace against the projector of each shape.
- The projectors are idempotent and have the irreducible character on every conjugacy class of S_7, S_8, S_9.
- The blocks agree exactly with explicit symmetrised vectors on all words (L: n = 8, 9; U: n = 7, 8).
- Multiplicities are 9, 14, 7, 7, 1, 2, 1 (K_0) and 23, 28, 10, 10, 1, 2, 1 (K_1), the same as in round 1. Multiplicity times dimension adds up to the number of words, so nothing is missing.

**All n.** Each block, times a positive factor, was expanded in s = n - n_0. Every coefficient matrix is positive definite by exact LDL^T, and again by an exact dyadic T with T^t C T strictly diagonally dominant.

| case | treatment |
|---|---|
| L, 14 blocks | s = n - 8; Ak_0 multiplied by n, Ak_11 by n^5 |
| U, 13 blocks | s = n - 7; Ak_11 multiplied by n |
| U:Ak_0 | kernel vector n^-\|w\| exact; empty word removed; n = 7..28 one by one; then s = n - 29, multiplied by n^4 |

**Second argument, without Specht modules.** Words of length at most 3 span a sum of submodules of functions on injections {1,2,3} -> [N]. By Frobenius reciprocity every irreducible piece contains a nonzero vector fixed by S_{N-3}. So K is PSD iff its restriction to these fixed vectors is PSD. That restriction has size 99 (K_0) or 173 (K_1) for every n in this range. It is positive exactly, apart from the one expected zero of K_1 for U, for n = 8..13 (L) and n = 7..13 (U).

**Controls.** A changed entry and a wrong sign are rejected. The L kernels are not PSD at n = 7, and the U kernels are not PSD at n = 6.

## 3. Counterexamples and k = 2

**First inequality, m = 6.** All tuples were summed exactly; every A_j is PSD and sum A_j = nI.

| (m,n) | matrices | value |
|---|---|---|
| (6,6) | 2 x 2 octahedron | W = -16/15 I |
| (6,6) | 3 x 3 spin-1 octahedron | W = +81/80 I |
| (6,6) | 6 x 6, q = 4/9 | -736255/531441 |
| (6,7) | 7 x 7, q = 2/5 | -15939/15625 |

**Second inequality.** E_wr was computed as a full matrix and equals alpha I + beta J exactly, so its eigenvalues are alpha (on vectors orthogonal to 1) and alpha + n beta (on 1).

| (k,n) | E_wr on 1-perp | E_wr on 1 | E_wo on 1 | ratio to the larger |
|---|---|---|---|---|
| (7,7) | **0.964541** | 0.936881 | 0.972614 | 1.008370 |
| (8,8) | 1.014594 | **1.026908** | 1.114866 | 1.085653 |
| (8,9) | 1.002792 | **1.005503** | 1.008703 | 1.003182 |

- At (7,7) the norm of E_wr comes from 1-perp. Testing only the vector 1 would give a value that is too small. The stored norms are the correct maxima.
- E_wo on 1 was summed over all 5040, 40320 and 362880 tuples, and matches a recursion over set sizes. The exact fractions are in the verdict file.
- None of the three families is unital, as round 1 said.

**k = 2, n = 3..28.** All 26 certificates pass: zero residual on every word pattern of length at most 6, exact kernel vectors, and every Gram block positive definite after removing the pinned index. The shape argument is not needed here, since each term is a square once its Gram matrix is PSD. Random complex 3 x 3 tuples at n = 3..6 agree to 3.2e-14 or better.

## 4. Defects (not blocking)

- **R2-D1, k = 2 files.** They omit two normalisations: a factor 1/|C_T| for each block (the order of the column group of its shape), and 1/n in front of the sum over A_k. Read literally, the identity fails: at n = 10, 203 of 279 patterns are nonzero. With these factors it is exact for all 26 values of n. The factors are positive, so the proof stands. Add them to the files.
- **R2-D2, round 1 Lean advice.** Round 1 says positivity by coefficients survives cancelling all factors 1 - j/n. In my normalisation it fails for L:Ak_0, L:Ak_11, U:Ak_0 (tail) and U:Ak_11, and the multipliers in section 2 are needed.

My first run had 9 failures out of 74 checks. They are exactly these two issues; the verdict file lists them.

## 5. Recommendation

**`RechtRe6/Statement.lean`: go**, with these conditions.
- Positive clause: n >= 8, d >= 1.
- Negative clause: n = 6 for d >= 2, and n = 7 for d >= 7. No witness with d < 7 was audited at n = 7.
- Assume n >= 6 in any "iff". For n < 6 the sum is empty and Lean's 0⁻¹ = 0 makes the inequality true.
- Write the normalising factor over the reals.

**`WeakVar77/Statement.lean`: go**, as failure at k = n = 7 for d >= 7. The upper bound must cover the whole space; since beta < 0 at (7,7), E_wr <= alpha I is enough.

**Not covered:** k = 2 for n >= 29 (open), the per-n files `m6_cert_*_n*.json`, and novelty. Do a literature search before any priority claim.
