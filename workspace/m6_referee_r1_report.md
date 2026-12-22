# Referee round 1: m = 6 uniform certificates and rational counterexamples

**Verdict: PASS.** I could not break any mathematical claim in scope. There are three documentation defects, and three items of the audit brief do not hold as written (section 4).

Verifier: `src/m6_referee_r1_verify.py`, 72 of 72 checks pass, exit code 0, about 16 s. It uses only the standard library and numpy, and shares no code with the generator or the earlier verifiers. Full data: `m6_referee_r1_verdict.json`.

## 1. Identity (Audit 1)

| check | lower (L) | upper (U) |
|---|---|---|
| all 1156 word patterns of length <= 7, exact polynomials in 1/n | 0 nonzero | 0 nonzero |
| random complex PSD tuples, W summed tuple by tuple, d = 2, 3, X_0 = 0 and X_0 > 0 | n = 8, 9: error <= 2.5e-13 | n = 7, 8, 9: error <= 1.3e-13 |
| same with integer arithmetic, d = 2 | n = 8: exact | n = 7: exact |
| full kernels on all words (sizes 400, 585, 820) | symmetric, positive definite | symmetric, PSD |

- K_1 of U has exactly one zero eigenvalue at n = 7, 8, 9. The vector y_w = n^-|w| is in the kernel exactly, and the rank is 399, 584, 819. The next eigenvalues are 0.0075, 0.0173, 0.0183.
- The spectrum of each full kernel equals the union of the block spectra with multiplicity dim(irrep), to relative error 4e-15. No irrep is missing.

## 2. Positivity for all n (Audit 2)

- **Completeness.** Let N = n for K_0 and N = n - 1 for K_1. The shapes are (N-j, mu) with |mu| = j <= 3. All seven are valid Young diagrams iff N >= 6, because (N-3, 3) needs N >= 6; at N = 5 it disappears. So K_1 needs n >= 7. Multiplicities are 9, 14, 7, 7, 1, 2, 1 for K_0 and 23, 28, 10, 10, 1, 2, 1 for K_1. The sum of multiplicity times dimension equals the number of words for all N >= 6.
- **Normalisation.** The exact Gram matrices of the basis vectors are positive definite for all N >= 6, so no factor vanishes or changes sign. The denominator prod(1 - j/n), j <= 5, is positive for n > 5.
- **Pivots.** For all 28 blocks, every coefficient matrix has strictly positive exact pivots. One interval [0, 1/n_0] is enough for 27 blocks.
- **U:Ak_0.** M v = 0 holds identically in 1/n for the 23 x 23 block. The entry of v at the empty word is 1, so deleting that index loses nothing. The 22 x 22 block is positive definite on 8 intervals with endpoints 0, 1/56, 1/28, 3/56, 1/14, 5/56, 3/28, 1/8, 1/7, with no gaps.
- **Controls.** The verifier rejects a changed coefficient and a wrong sign. The L kernel is not PSD at n = 7, and the U kernel is not PSD at n = 6, as the counterexamples require.

## 3. Counterexamples (Audit 3), all exact

| case | matrices | value |
|---|---|---|
| (6,6) lower | 2 x 2 octahedron | W = -16/15 I |
| (6,6) upper | 3 x 3 spin-1 octahedron | W = +81/80 I |
| (6,6) lower | 6 x 6 rational, q = 4/9 | -736255/531441 |
| (6,7) lower | 7 x 7 rational, q = 2/5 | -15939/15625 |
| (6,7) lower | 7 x 7 rational, q = 11/27 | -418817152/387420489 |

The rational rows agree four ways: all injective 6-tuples (720 or 5040), a recursion over index subsets, the 2 x 2 step matrix, and Re(1 + iq)^6. In each case A_j is PSD and sum A_j = nI.

| second inequality | norm of E_wo at least | norm of E_wr | ratio |
|---|---|---|---|
| (7,7) | 0.972614 | 0.964541 | 1.008370 |
| (8,8) | 1.114866 | 1.026908 | 1.085653 |
| (8,9) | 1.008703 | 1.005503 | 1.003182 |

(7,7) was also summed over all 5040 tuples. (8,8) and (8,9) use the exact subset recursion and the scalar recursion, not a tuple-by-tuple sum. The quoted Q(sqrt 2) values and the De Sa values are also correct.

## 4. Defects and corrections

**Documentation defects (not blocking)**
- D1. The certificates store the number of subintervals but not the endpoints, so the declared covering cannot be checked. I built my own. Add endpoints to the files.
- D2. For U:Ak_0 the certificate says 6 subintervals and `step7_verdict.json` says 8.
- D3. The q = 11/27 witness has no file. The value is correct.

**Audit brief items that do not hold as written**
- The second-inequality witnesses are **not unital**: neither sum B_j nor sum B_j^2 is a multiple of I. The conjecture assumes only PSD matrices, so they remain valid counterexamples, but the paper must not call them unital.
- The violation is a ratio above 1. At (7,7), E_wo itself is below 1.
- The threshold min_eig >= -1e-12 fails for K_1 of U at n = 9 (-2.7e-12). This is rounding on a matrix of norm 1.6e5; exactly, the eigenvalue is 0.

**My own script** first reported three failures: two from a bad scaling in my Gram check, one from the threshold above. All three were resolved by exact arithmetic; the verdict file lists the changes.

**Not audited:** the finite certificates per n, the k = 2 certificates (n = 3..28), the SDP values, and novelty or priority.

## 5. Lean 4 assessment (Audit 4)

| | L | U |
|---|---|---|
| kernel entries | 1008 | 1008 |
| entries of the form a + b/n | 1007 | 967 |
| nonzero coefficients over the common denominator | 7055 | 7189 |
| maximum degree in 1/n | 6 | 10 |
| maximum bits after clearing denominators | 31 | 34 |
| positivity data as audited (integers) | 11313 | 34037 |
| positivity data after the steps below | 7746 | 14157 |

Direct formalization over Z[n] with orbit patterns looks feasible. The identity is small; positivity is the main cost. I found moderate savings, not a dramatic one.

1. **Store K as a + b/n.** In L only one entry (K_1 at the pair ab, cde) is not of this form. This takes about 2000 integers of at most 22 bits.
2. **Drop the cubic block of K_1.** The length-7 words force K_1(u,v) = K_0(u,v) whenever |u| = |v| = 3. That removes 468 of the 1008 entries, leaving 540 distinct ones.
3. **Cancel denominators.** Most blocks are divisible by some or all of the factors 1 - j/n. Degrees fall from 6-12 to 1-8.
4. **Avoid interval maps.** On [0, 1/n_0] the coefficient matrices are, up to positive constants, the coefficients in s = n - n_0. So Lean can prove a sum of s^r C_r with each C_r positive definite.
5. **U:Ak_0.** Replace the 8 intervals (104 matrices) by the exact points n = 7..28 plus one tail n >= 29 (35 matrices). Tested, all positive definite.
6. **Positive definiteness of a constant matrix C.** Give a dyadic T with T^T C T strictly diagonally dominant. This worked for every coefficient matrix in the fully cancelled form, with at most 5 fractional bits in T after a power-of-two scaling. The kernel then checks integer products and row sums, with no rational pivots. T differs from matrix to matrix. I did not run this test on the 22 separate points in step 5.

Use one module per block; Ak_0 and Ak_1 are the largest. A smaller word basis was not tried, since it needs a new SDP solve. For the negative direction, the 2 x 2 octahedron (n = 6) and q = 2/5 (n = 7) are the simplest witnesses.
