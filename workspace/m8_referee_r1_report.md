# Hostile referee, round 1: m = 8 thresholds

**Verdict: PASS.** 125 of 125 checks pass, exit code 0, 34 s (8 processes).
Verifier: `src/m8_referee_r1_verify.py` (stdlib, numpy, sympy; no import from this repository; the earlier m = 6, 7, 8 scripts were not opened).

## What is confirmed

For A_1, ..., A_n PSD (complex Hermitian, any size d) with A_1 + ... + A_n <= I, let
W = n^8/(n)_8 * (sum of A_i1 ... A_i8 over distinct indices). For n >= 8:

- W >= -I for all such tuples (all d) if and only if n >= 14.
- W <= I for all such tuples (all d) if and only if n >= 11.
- Hence the norm bound |W| <= 1 holds for all d if and only if n >= 14.

The "if" parts hold for every n in the range at once. Zhong's theorem is not used.

## Audit 1: the identity

- Each file stores 1,795 entries: one per orbit up to transposition. All 499 ordered orbits of K0 and 2,885 of K1 are covered, with no duplicate.
- A word of the free algebra has only finitely many cuts rev(u) v and rev(u) a v, so its coefficient contains no sum over free letters. The identity is therefore a finite list of polynomial identities in x = 1/n.
- The residual was computed for **all 26,443** word patterns of length 0 to 9, not only the reachable ones. It is zero for all of them, for both L and U.
- Reachable patterns: 2,396 (1,301 up to reversal). Length 8: 647. Length 9: 1,337. Two methods (cutting words; multiplying out P0 x P0) give the same set and the same coefficients. A third count from the definition agrees for lengths 8 and 9.
- 16 random complex tuples, d = 2, 3, with A_0 = 0 and A_0 > 0: n = 11, 12 (U), n = 14, 15 (L), and four more at n = 9, 11 with a literal double sum over all pairs of words (the n = 11 tuples have d = 2). Largest residual 7.8e-15. The right side is positive definite in every case with n >= n0.
- W was computed by subset DP, which agrees with brute force over all 40,320 words at n = m = 8.

## Audit 2: positivity for all n >= n0

- The 12 shapes and the multiplicities 5,10,10,10,5,10,5,1,3,2,3,1 (K0) and 15,30,25,25,9,18,9,1,3,2,3,1 (K1) are confirmed. The sum of multiplicity * dim equals |P0| identically in N, with hook-length dimensions. All shapes are partitions for N >= 8.
- Blocks were rebuilt from lifts of functions on injective r-tuples with zero marginals. The lifts are linearly independent for every N >= 8 (exact Gram matrices), so together with the multiplicity count no component is missing.
- Test of the block construction: for full dense kernels (sizes 2081, 3610, 3610) the 12 blocks reproduce the entire spectrum with multiplicities, relative error about 1e-14.
- All 24 blocks per side are positive definite on 0 <= 1/n <= 1/n0. Method: exact Bernstein coefficient matrices, each with positive rational LDL^T pivots. Subintervals share exact rational endpoints, so there is no gap.

| side | range | positive pivots | blocks that needed subdivision |
|---|---|---|---|
| L | n >= 14 | 2,641 | none |
| U | n >= 11 | 4,351 | Ak_0 (5), Ak_1 (2), Ak_2 (2) |

- U, block Ak_0: y_w = n^-|w| is in the kernel identically in 1/n. The entry of y at the empty word is 1, so positive definiteness of the 14 x 14 block without that row proves the 15 x 15 block is PSD.
- The denominator (1-x)(1-2x)...(1-7x) is positive: in s = n - n0 all its coefficients are positive.

### Negative controls (all behave as required)

- Wrong sign: rejected. Changing any one of the 1,795 stored entries breaks the identity.
- A copy of the L file with one coefficient changed by 1/16384 makes the whole script exit with code 1.
- Negated block and tampered diagonal entry: rejected.
- The L kernel is not PSD at n = 13 and the U kernel is not PSD at n = 10 (negative leading minors in 12 of 24 blocks each).

## Audit 3: counterexamples (exact fractions)

All matrices are PSD, sum to n I, and satisfy W 1 = c 1 with the c below. Each c matches the file exactly, and also matches a three-term recurrence derived for this audit. At n = 8 it also matches direct products over all 8! orders.

| side | n | d | c |
|---|---|---|---|
| lower | 8 | 8 | -1.645549 |
| lower | 9 | 9 | -1.456069 |
| lower | 10 | 10 | -1.296080 |
| lower | 11 | 11 | -1.187175 |
| lower | 12 | 12 | -1.097366 |
| lower | 13 | 13 | -1.034824 |
| upper | 8 | 3 | 81/80 (spin-1 octahedron and two identities, W = 81/80 I) |
| upper | 8 | 36 | 1.875118 |
| upper | 9 | 45 | 1.413636 (and 1.368256 for the step 17 file) |
| upper | 10 | 55 | 1.115024 (same matrices in both files) |

## Attempt to break the positive side

A floating-point grid over the same three-parameter family found no violation for n = 14..21 (lower) and n = 11..18 (upper). The lower value closest to -1 is -0.984753, at n = 14. This is a sanity check, not part of the proof.

## Remarks (none affects the verdict)

1. "Fails" means fails for some d. The witnesses give failure for every d at least the size in the table (add an identity block). Thresholds for a fixed smaller d are not determined; any statement should say "for all d".
2. `degree_in_1_over_n: 1` and `rounding_bits: 14` in the step 18 verdict describe how the kernel was made. The stored numerators have degree 8 (up to 14 for some U entries) and denominators up to 2^15. The two labels were not checked and are not needed.
3. The values in `m8_p0_table.json` and the `corr_mineig` fields are floating point. They were not audited and are not used.
4. Not covered: Lean formalisation, literature priority, and mission 1 of step 18 (WeakVarK2).

## Failures during development

The first full run gave 118/125. All seven failures were errors in this verifier, and no acceptance threshold was changed: the random generator often produced a singular A_0 where a positive definite one was required (5), and the dimension of the trivial shape was a float (2). Identity residuals in that run were already below 1e-14.
