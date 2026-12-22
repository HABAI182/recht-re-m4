# Hostile referee, round 2: m = 8 thresholds

**Verdict: PASS.** 347 of 347 checks pass, exit code 0, about 19 s (12 processes).
**m = 8 is cleared for the unified paper**, with the wording in section 5.

Verifier: `src/m8_referee_r2_verify.py` (standard library and numpy, no import from this project). I read the round 1 report, the m = 7 round 2 report and the project notes. I did not open any of the forbidden scripts, including the round 1 verifier.

## 1. What is confirmed

Let A_1, ..., A_n be PSD (complex Hermitian, any size d) with A_1 + ... + A_n <= I, and let
W = n^8/(n)_8 * (sum of A_i1 ... A_i8 over distinct indices). For n >= 8:

| statement | holds for all d iff |
|---|---|
| W >= -I | n >= 14 |
| W <= I | n >= 11 |
| norm of W <= 1 | n >= 14 |

Zhong's theorem is not used.

## 2. Check 1: the identity

- The two files each hold 1,795 entries, without duplicates, covering all 499 + 2,885 ordered orbits.
- Expanding P0 x P0 with A_0 = I - (A_1 + ... + A_n) gives terms on exactly 2,396 word patterns. This is the same set as the patterns that can be cut as rev(u) v or rev(u) a v.
- None of the other 24,047 patterns of length <= 9 receives any term.
- The residual is the zero rational function of n on every pattern, for L and U.
- 24 random complex tuples, d = 2, 3, 4, each with A_0 = 0 and A_0 > 0, at n = 11, 12 (U) and n = 14, 15 (L): largest error 1.2e-14. Each of the n + 1 summands was tested separately. All are positive definite, except the A_0 summand when A_0 = 0, which is zero up to rounding.

## 3. Check 2: positivity for all n >= n0

**Method.** Each block is a trace of the kernel against the Young projector, computed symbolically in N (N = n for K0, N = n - 1 for K1). Round 1 used zero-marginal functions and Moebius subintervals instead.

**The block construction is complete.**
- The Murnaghan-Nakayama tables of S_8 and S_9 satisfy orthogonality. The 12 symbolic characters agree with them on every class.
- The projectors on tuples of length 1 to 4 are idempotent and mutually orthogonal, exactly, for N = 8 and 9.
- The multiplicities are 5,10,10,10,5,10,5,1,3,2,3,1 (K0) and 15,30,25,25,9,18,9,1,3,2,3,1 (K1). Multiplicity times dimension adds up to |P0| as a polynomial identity in N.
- The features are linearly independent for every N >= 8 (exact Gram matrices), so no component is missing.
- At N = 8 the dense kernels (sizes 2081 and 3610) have the same spectrum as the 12 blocks with multiplicities, relative error below 1e-14. This also holds for a random invariant kernel.

**Positivity.** Every matrix below passes exact Fraction LDL^T, and also has an exact dyadic lower-triangular T with T^t C T strictly diagonally dominant. T needs only 6 fractional bits after power-of-two scaling.

| blocks | expansion | multiplier |
|---|---|---|
| L, all 24 | s = n - 14 | none |
| U, 21 blocks | s = n - 11 | none |
| U:Ak_1, U:Ak_2 | s = n - 11 | n |
| U:Ak_0 (14 x 14 after pinning) | n = 11, 12, 13, 14 one by one, then s = n - 15 | none |

- This is 104 matrices for L and 140 for U.
- The multipliers belong to features averaged over their free letters. Another basis may need others.
- U:Ak_0: y_w = n^-|w| is in the kernel identically in n. Its entry at the empty word is 1, so positive definiteness of the block without that row proves the full block PSD.
- All cancelled factors, and the denominator (n-1)...(n-7), are positive in the range used.

**Negative controls.**
- The L kernel is not PSD at n = 13, and the U kernel is not PSD at n = 10 (12 of 24 blocks fail in each case, as in round 1).
- Wrong sign, altered kernel entries, negated blocks and altered blocks are all rejected.
- I ran the whole script on two tampered copies. One had a single L coefficient changed by 1/16384. The other had one witness parameter changed. Both runs end with exit code 1, and only the affected checks fail.

## 4. Check 3: counterexamples, exact

For all nine witnesses: the matrices are PSD (LDL^T), they sum to n I, and W 1 = c 1 with c equal to the value in the file.

| side | n | d | c |
|---|---|---|---|
| lower | 8 | 8 | -1.645549 |
| lower | 9 | 9 | -1.456069 |
| lower | 10 | 10 | -1.296080 |
| lower | 11 | 11 | -1.187175 |
| lower | 12 | 12 | -1.097366 |
| lower | 13 | 13 | -1.034824 |
| upper | 8 | 36 | 1.875118 |
| upper | 9 | 45 | 1.413636 |
| upper | 10 | 55 | 1.115024 |

- The three-term recurrence was compared with an exact subset DP over full matrices for **all nine** witnesses, not only n = 8 and 9. The DP works modulo primes and uses CRT with a proven bound on the entries.
- The witness file stores only parameters. The matrices are A_j = I - beta P + beta n z_j z_j^t + kappa (1 z_j^t + z_j 1^t). For the upper side, add the space of pairs (dimension n(n-1)/2) with the identity and e (T_j + T_j^t), where T_j e_l is the projection of e_{jl} to the S^(n-2,2) part. The paper must state these matrices, because the file does not.

## 5. Conditions on the wording

1. Say "for all d". A failure means failure for some d: each witness gives failure for every d at least the size in the table (add an identity block). Thresholds for a fixed smaller d are not determined.
2. Assume n >= 8 in every "iff". For n < 8 the sum is empty.
3. State that positivity is computer-assisted with exact rational arithmetic, and that m = 8 is not in Lean.

## 6. Not covered

- Literature priority of the m = 8 thresholds. Search before any claim of novelty.
- The floating-point table `m8_p0_table.json` and the `corr_mineig` fields. They are not used.

## 7. Failures during development

The first full run gave 312 of 345. All 33 failures were errors in my script:
- 27 came from a wrong guess about the certificate format. I had put an extra weight n^L/(n)_# on each orbit. The identity then failed badly (errors about 1e5). The equations for short words show that the weight is 1, so the stored number is the kernel value itself.
- 6 came from reshaping an empty array.

With the wrong weight, every block still passed the positivity tests. So positivity alone would not detect a misread format. The identity and the random matrices do, and the final run uses the same kernel for both parts.

No tolerance was changed. Two checks (denominator positivity, L and U) were added after the first passing run.
