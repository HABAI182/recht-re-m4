# Referee Report, Round 1 — Recht–Ré, m = 4, all n >= 4, all d >= 1

**Verdict: PASS.** I tried to break the identity, the n = 4 case, the PSD claims and the reduction. None broke. There are no blocking issues. Six minor notes are in Section 6.

**Independence.** I read only `CLAUDE.md`, the contract, the blueprint and `certificate_exact.json`. I opened no other file in `src/` and none of the author's logs. All results below come from `src/referee_r1_verify.py` (log: `workspace/logs/referee_r1_verify.log`, 10.8 s wall, OVERALL: PASS).

**Not covered.** No literature or novelty check (outside the permitted reading list), and no Lean code.

## 1. Edge case n = 4 — clean

- For k >= 1, O_k has 3 elements, so the sum over four distinct indices is empty.
- q_1(4) = 0 exactly for both signs. The formal weight q_1/(n-1)_4 reduces to 1/(2(n-2)) for U and to (2n^2-14n+25)/(2(n-2)(n-3)^2) for L. Neither has a pole on n >= 4.
- **No 0/0 is used.** The free-algebra expansion at n = 4 omits the term entirely and still gives exact equality. The local evaluator does the same. Symbolically, the k >= 1 `sym2` part contributes 0 at n = 4 to every pattern with at most 4 distinct letters; patterns with 5 distinct letters do not exist at n = 4.
- For k = 0, N_0 = 4 and (4)_4 = 24, so that term is present and finite.
- The other weights at n = 4 are 1/(N_0-1) = 1/3, 1/(N_1-1) = 1/2 and 1/N_1 = 1/3.
- The Gram entries have 35 distinct reduced denominators. In s = n-4 each has nonnegative coefficients and a positive constant term, so none vanishes for real n >= 4.
- All 76 upper-triangle formulas printed in the blueprint equal the JSON entries in Q(n), and every JSON matrix is symmetric.

## 2. The algebraic identity — verified by three separate methods

**(a) Brute force.** Full expansion in Q<A_1,...,A_n> with A_0 = 1 - sum A_i, literal sums over x and over all distinct (x,y,z,w), and `Fraction` arithmetic. No orbit counting. Exact equality for n = 4, 5, 6, 7 and both signs (up to 14498 words occurring at n = 7).

**(b) Symbolic in n.** For a word pattern on a variable set V, let D(word; V) be the sum over all assignments of pairwise distinct values in {1..n} to V. Three elementary rules suffice:
1. A product of two such sums sharing the variables S equals the sum, over all partial matchings of the two private variable sets, of the merged sums. Reason: each pair of injective assignments agreeing on S determines exactly one set of coincidences between private variables.
2. If m variables of V are unused and u are used, D(word; V) = (n-u)(n-u-1)...(n-u-m+1) D(word). The same rule holds when some factors are zero.
3. For j free in {1..n}, j is either one of the variables in V or a new distinct one. This handles A_0 = 1 - sum_j A_j.

The hats are removed with sum_x ê_i(x)^* A ê_j(x) = sum_x e_i(x)^* A e_j(x) - (1/N) E_i^* A E_j, where E_i = sum_x e_i(x). All 76 set-partition patterns of length <= 5 then have coefficient 0 in Q(n) for RHS - (c_n - eps S_4). A zero coefficient on every pattern proves the identity for every integer n >= 4. For n = 4, Section 1 covers the `sym2` term.

**(c) Interpolation with a degree bound.** A second evaluator reads the coefficient of one concrete word by splitting it at the middle letter, without using rule 1. Every summand is (rational weight) x (count). The count has degree 0 for trivial and mean terms, <= 1 for the sum over x (the finitely many letters of the word plus a constant times n-b), and <= 4 for the sum over x,y,z,w. With the common denominator L(n):

| | L(n) | degree bound D | integers checked |
|---|---|---|---|
| U | n^4 (n-1)^2 (n-2) | 9 | 5..14 (D+1 = 10) |
| L | n^3 (n-1)^2 (n-2) (n-3)^2 | 10 | 5..15 (D+1 = 11) |

L(n) is nonzero at all these integers and all 76 coefficients vanish there, so the numerators are identically zero. n = 4 was checked separately with the k >= 1 `sym2` term absent.

**Controls.** The checker rejects a perturbed Gram entry, the wrong sign of S_4, and a version with e_i in place of e_i^* (no word reversal). The adjoint therefore matters, and the certificate handles it correctly.

## 3. Exact PSD certification for all real n >= 4

For all 12 blocks G = P L D L^T P^T holds identically in Q(n). Every denominator in L and D is positive on n >= 4 by the coefficient test in s. The factors were re-read from `workspace/ldlt_exact.json` and checked again.

| block | pivot order | rank | pivot numerator degrees | status |
|---|---|---|---|---|
| U:A0_triv | ab, 1 | 2 | 1, 4 | positive |
| U:A0_std | xy, yx | 2 | 1, 8 | positive |
| U:A0_sym2 | — | 1 | 2 | positive |
| U:A1_triv | 1a, a, 1, a1, ab | 4 | 2, 2, 7, 13, 0 | positive; last pivot identically 0 |
| U:A1_std | x1, xy, x, 1x, yx | 4 | 3, 5, 5, 13, 0 | positive; last pivot identically 0 |
| U:A1_sym2 | — | 1 | 3 | >= 0, zero exactly at n = 4 |
| L:A0_triv | ab, 1 | 2 | 1, 4 | positive; second pivot needs the certificate below |
| L:A0_std | xy, yx | 2 | 1, 4 | positive |
| L:A0_sym2 | — | 1 | 2 | positive |
| L:A1_triv | ab, 1a, a1, 1, a | 5 | 3, 8, 7, 10, 21 | positive |
| L:A1_std | x1, xy, 1x, x, yx | 4 | 3, 7, 5, 15, 0 | positive; last pivot identically 0 |
| L:A1_sym2 | — | 1 | 4 | >= 0, zero exactly at n = 4 |

"Positive" means that all coefficients in s are >= 0 and the constant term is > 0, except for the second pivot of L:A0_triv.

**The exceptional minor, L:A0_triv.** The numerator is p(s) = 175 s^4 + 400 s^3 - 1534 s^2 + 2288 s + 911. It is not a global sum of squares, since p(-3) < 0. On s >= 0:

    p(s) = 175 s^4 + 400 s (s - 767/400)^2 + (326911/400) s + 911  > 0.

An exact Sturm count also gives no root in (0, oo).

**Kernels.** The claimed kernel vectors (0,1,-1,1,-1) for both A1_std blocks and (1,(n-1)/n,(n-1)/n^2,(n-1)/n^2,(n-1)(n-2)/n^2) for U:A1_triv satisfy G v = 0 in Q(n). The blueprint's deletion argument is also correct: if Gv = 0 and v_j != 0, subtracting a multiple of v removes the j-th coordinate of any vector without changing the quadratic form.

## 4. From the identity to the operator-norm theorem

1. **Real G, complex A_k.** Write G = sum_r d_r l_r l_r^T with d_r >= 0 and l_r real. Set B_r = sum_i l_{r,i} e_i. Since l_r is real, B_r^* = sum_i l_{r,i} e_i^*, so sum_{ij} G_ij e_i^* A_k e_j = sum_r d_r B_r^* A_k B_r. For any vector v, <v, B_r^* A_k B_r v> = <B_r v, A_k B_r v> >= 0. No commutativity and no reality of A_k is used. The factors of B_r may themselves contain A_k; this does not matter.
2. **Standard and sym2 terms.** The same argument applies for each fixed x, with ê_i(x) in place of e_i. Each f_{xyzw}^* A_k f_{xyzw} is >= 0, and q_k/(N_k)_4 >= 0 when the term is present.
3. **Slice statement.** If A_i >= 0 and sum A_i <= I, then A_0 >= 0 and c_n I - eps S_4 >= 0 for eps = +1 and -1. Substituting matrices into an identity of the free algebra is legitimate because it is a *-homomorphism. A_0 may be singular or zero; no inverse or square root is used.
4. **S_4 is Hermitian.** The adjoint reverses the word, and reversal permutes the ordered 4-tuples of distinct indices. Hence -c_n I <= S_4 <= c_n I gives ||S_4|| <= c_n.
5. **Scaling.** Let P_1 = sum A_i and lambda = ||P_1||. If lambda > 0, then A_i/lambda satisfies the slice hypothesis because P_1 <= lambda I. S_4 is homogeneous of degree 4, so ||S_4(A)|| <= c_n lambda^4.
6. **Matching the statement.** P_1 is PSD, so ||P_1^4|| = lambda^4 and c_n lambda^4 = n(n-1)(n-2)(n-3) ||(P_1/n)^4||. Dividing by n(n-1)(n-2)(n-3), which is > 0 for n >= 4, gives the contract's inequality.
7. **lambda = 0.** Then P_1 = 0. From 0 <= A_i <= P_1 = 0 every A_i = 0, and both sides are 0.
8. **d = 1 and singular P_1** need no separate treatment. Both were tested.

**Numerical test.** 214 random tuples x 2 signs, n in {4,5,6,8,12}, d in {1,2,3,5}, complex Hermitian. Cases: A_0 > 0, A_0 singular, A_0 = 0, rank-deficient A_k, some A_k = 0, singular P_1, P_1 = 0, and A_i = I/n.
- Largest identity error: 9.8e-15.
- Smallest eigenvalue of any single LDL^T summand: -3.0e-14.
- Largest ratio to the bound: 1.000000000000 for +S_4 (reached at A_i = I/n) and 0.333 for -S_4. These samples are random, not adversarial, so 0.333 says nothing about sharpness.

## 5. Lean 4 readiness

- **PSD.** `ldlt_exact.json` gives each form as sum_r D_r B_r^* A_k B_r. It also stores the pivots as integer polynomials in s, so with n = s + 4 nearly every sign goal is a `positivity` goal. For L:A0_triv use the certificate above.
- **Hard spot.** The factors are explicit but not small. L:A1_triv has a last pivot of degree 21/20 with coefficients up to 16 digits and L entries of degree up to 13. Checking G = L D L^T with `field_simp; ring` may be slow there. Clear denominators by hand and prove it entry by entry. All other pivots have numerator degree <= 15.
- **Zero pivots.** U:A1_triv, U:A1_std and L:A1_std have rank 4. Drop the fifth summand.
- **n = 4.** Lean's convention x/0 = 0 would make q_1/(n-1)_4 equal 0 at n = 4, which is harmless because the sum is empty. It is cleaner to use the reduced weights from Section 1, which need no case split.
- **Natural subtraction.** Cast n to the field first and substitute n = s + 4 to avoid truncation in n-1, ..., n-4.
- **Main cost.** The identity for symbolic n over Finset sums is the real work. The three rules in Section 2(b) are the lemmas needed. Only 41 patterns occur (30 up to reversal).

## 6. Minor notes (none blocking)

1. **Positivity claim.** Blueprint check 3 says L:A0_triv is the only exception to "nonnegative coefficients and positive constant term". Both A1_sym2 blocks are also exceptions, because q_1(4) = 0. They are still >= 0, so PSD holds.
2. **"30 word patterns ... length <= 5".** There are 76 patterns, or 51 up to reversal; 30 is the number that *occur*. The text should say that the other 21 have coefficient zero on both sides. I checked all 76.
3. **Real G.** The blueprint should state that G is real symmetric and give the one-line argument in Section 4.1, since the A_k are complex.
4. **Scaling.** The blueprint does this in one sentence. The final text should include Section 4, steps 4-7.
5. **Contract status text.** The contract says the case is open "even for n = 4"; the blueprint disputes this. I did not adjudicate it. Together with the novelty claim and all citations, it must be settled by a literature check before publication.
6. **Method remark.** The blueprint's exactness claim for degree-2 multipliers is marked as recalled from memory. The proof does not use it. Cite it properly or delete it.
