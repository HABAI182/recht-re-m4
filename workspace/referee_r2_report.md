# Referee Report, Round 2 — Recht–Ré, m = 4, all n >= 4

**Verdict: PASS for the mathematics.** The inequality written in the contract is proved, and `Statement.lean` can be frozen from that formula.

**One required check could not be completed.** I could not read the 2012 paper. WebSearch and WebFetch were both denied in this session. The formula is confirmed only against the task text, the contract and Zhao's paraphrase. See Section 1.3. This limits what may be claimed about the *conjecture*, not the theorem.

**Independence.** I read only the seven permitted files. I opened no script or log of the author or of Referee 1. My verifier uses its own exact polynomial and rational-function arithmetic, with no computer algebra system. I had read Referee 1's report, so I knew their methods, but not their code.

Evidence: `src/referee_r2_verify.py`, log `workspace/logs/referee_r2_verify.log`, 11.4 s, exit code 0, OVERALL: PASS. An earlier run stopped on a bug in my own division routine. I fixed it, and the log is from the complete rerun.

## 1. Statement alignment

### 1.1 The four sub-questions

| Question | Answer | Reason |
|---|---|---|
| Number of distinct ordered 4-tuples = n(n-1)(n-2)(n-3) = n!/(n-4)! | Yes | Choose the entries in order; also enumerated for n = 4..9 |
| c_n = n(n-1)(n-2)(n-3)/n^4 exact | Yes | Multiply the inequality by the tuple count: the right side is c_n times the fourth power of the norm of P_1 |
| Norm of (P_1/n)^4 equals norm(P_1)^4/n^4, also for singular P_1 | Yes | For self-adjoint X, norm(X^2) = norm(X)^2. Apply it twice. Invertibility is not used |
| -c_n I <= S_4 <= c_n I implies norm(S_4) <= c_n | Yes | S_4 is self-adjoint because reversing a tuple permutes the distinct tuples; its spectrum lies in [-c_n, c_n] |

The slice form and the norm form are equivalent. From slice to norm, scale by lambda = norm(P_1). If lambda = 0, then 0 <= A_i <= P_1 = 0, so every A_i = 0. From norm to slice, 0 <= P_1 <= I gives norm(P_1) <= 1.

### 1.2 Infinite dimensions: yes

The theorem holds for positive elements of any unital C*-algebra, hence for bounded positive operators on any complex Hilbert space. Each step used is available there:
1. The identity is an identity in the free *-algebra over Q, for each n, so it can be evaluated in any unital *-algebra over the complex numbers.
2. If A >= 0, write A = C^* C. Then B^* A B = (CB)^*(CB) >= 0.
3. Sums and nonnegative real multiples of positive elements are positive.
4. P_1 <= norm(P_1) 1, and a self-adjoint S with -c 1 <= S <= c 1 has norm at most c.

Non-unital algebras follow by passing to the unitization. No trace, dimension, inverse or eigenvector is used. The real symmetric case follows because a real symmetric PSD matrix is a complex Hermitian PSD matrix with the same operator norm.

### 1.3 Not verified: the 2012 text itself

- Zhao's introduction describes the conjecture only "roughly" (its own word). It agrees with the contract's formula but does not state it.
- **Open question for the authors.** My recollection, unverified, is that the 2012 conjecture contains *two* inequalities: this one, and a second one with symmetrized products. If so, this result settles only the first at m = 4, and "complete resolution of m = 4" would be too strong. Read arXiv:1202.4184 before any such claim is made.

## 2. `ldlt_exact.json`

All 12 blocks pass, in exact arithmetic:
- L D L^T equals G in Q(n) after the stored permutation. G was read from `certificate_exact.json`; the copy in `ldlt_exact.json` is identical.
- L is unit lower triangular in every block.
- Every divisor literally printed in L and D has nonnegative coefficients in s = n-4 and a positive constant term. None vanishes for real n >= 4.
- The stored `D_in_s` data agree with D, and the stored kernel vectors are correct.

| Block | Nonzero pivots (numerator/denominator degree) | Zero pivot |
|---|---|---|
| U:A0_triv | 1/1, 4/4 | – |
| U:A0_std | 1/0, 8/7 | – |
| U:A0_sym2 | 2/0 | – |
| U:A1_triv | 2/1, 2/1, 7/6, 13/12 | fifth |
| U:A1_std | 3/1, 5/3, 5/3, 13/11 | fifth |
| U:A1_sym2 | 3/0, zero at n = 4 | – |
| L:A0_triv | 1/1, **4/4 (mixed signs)** | – |
| L:A0_std | 1/0, 4/3 | – |
| L:A0_sym2 | 2/0 | – |
| L:A1_triv | 3/2, 8/7, 7/6, 10/9, 21/20 | – |
| L:A1_std | 3/1, 7/5, 5/3, 15/13 | fifth |
| L:A1_sym2 | 4/1, zero at n = 4 | – |

**Elementary positivity: yes, for every pivot.** All pivots except one have nonnegative coefficients in s. The exception is the second pivot of L:A0_triv, with numerator p(s) = 175 s^4 + 400 s^3 - 1534 s^2 + 2288 s + 911. It has a certificate simpler than the stored one:

    p(s) = 175 s^4 + s (400 s^2 - 1534 s + 2288) + 911
    1600 (400 s^2 - 1534 s + 2288) = (800 s - 1534)^2 + 1307644

Every term is nonnegative for s >= 0, and p(s) >= 911. Sturm's theorem is not needed. The stored certificate is also correct.

## 3. The identity, expanded directly from L and D

G is not used anywhere in this section.

| Test | Scope | Result |
|---|---|---|
| Literal expansion in the free algebra, A_0 = 1 - sum A_i, literal sums over x and (x,y,z,w) | n = 4, 5, 6, 7, both signs | Exact equality |
| Symbolic in n: coefficients of all 76 word patterns of length <= 5, as rational functions | Both signs | All 76 differences are 0 in Q(n) |
| The same coefficients at concrete integers, against a degree bound | U: bound 66, 67 integers n = 5..71. L: bound 90, 91 integers n = 5..95. Plus n = 4 with the empty sum left out | Exact equality |
| Controls: one L entry changed by 1e-9; wrong sign of S_4 | n = 5 and n = 4 | Both rejected |

**Why this covers every n >= 4.** The word w fixes the special letter k and the split into left and right factors. A sum over x then has one term for each letter of w and equal terms for the remaining letters. The number of those is n-b (b = number of distinct letters in w) for both k = 0 and k >= 1. For the four-index sum, g unnamed letters can be chosen in (n-b)(n-b-1)...(n-b-g+1) ways. These counts are exact for every integer n >= b, so vanishing in Q(n) proves the identity for all n. At n = 4 and k >= 1 the four-index sum is empty and its symbolic count is also 0.

The second and third rows share one coefficient routine. The first row is separate code and agrees with them.

**Matrix tests**

| Case | Result |
|---|---|
| 78 random tuples; n = 4, 5, 6; d = 1, 2, 3, 5; complex and real; A_0 > 0, singular or 0 | Identity error at most 2.2e-15; smallest eigenvalue of any single summand -1.1e-14 (roundoff) |
| d = 1 in exact rationals, including the edge points | Exact equality |
| A_i = I/n | U: both sides are 0 and every summand is 0. L: both sides are 2 c_n I |
| All A_i = 0; A_1 = I and the others 0 | S_4 = 0; both sums equal c_n I |
| Zhao's quadruple | sum = I and S_4 = -I/16 exactly. U-sum = (5/32) I, L-sum = (1/32) I, every summand PSD |
| Singular P_1, not normalized | Norm inequality holds |

Zhao's matrices are not printed in the introduction. I used half the rank-one projections onto the two axes and the two diagonals. This choice reproduces Zhao's stated value (1+sqrt 2)/64, which supports the identification.

## 4. Wording to correct

None of these affects the proof. **Items 1–4 should be fixed before any article is written.**

**`conjecture_contract.md`**
1. **"OPEN (even for n = 4 ...)"** conflicts with Zhao's introduction, which says Lai–Lim's computation verified (m,n) = (4,4) and (4,5) and that the *general* m = 4 case remains open.
2. **"THE SOLE REMAINING OPEN CASE"** and **"COMPLETE RESOLUTION"** are unsupported by the files here. They need a literature search and the check in Section 1.3.
3. **"m = 3: Proved for ALL n >= 3 (Zhang 2018 / ...)"** is unsupported. Zhao says only that the cases of two and three matrices "admit positive results". Check the range of n in each cited paper; I recall, unverified, a restriction to n = 3k in Zhang's note.
4. **"m >= 5: Disproved"** says too much. Zhao supports failure at product length five. The blueprint's own table finds no violation for m = 5 and n = 6, 7, 8. State exactly which (m,n) are refuted.
5. **"Verified Status (2026-12-22)"** is dated after this review (2026-12-21), and no source for the verification is given.
6. **"Equivalently"** should include the scaling step and the case P_1 = 0.

**`step1_proof_blueprint.md`**

7. Check 3 lists L:A0_triv as the only exception to "positive constant term". Both A1_sym2 blocks are also exceptions, since they vanish at n = 4.
8. "All 30 word patterns" should say that there are 76 patterns and that the ones not occurring have coefficient 0 on both sides.
9. (N_k)_4 is a falling factorial and should be defined. In the type names, "1" means the letter A_k, while `''` means the identity; this is easy to misread.
10. The last term is 0/0 at n = 4, k >= 1. Print the reduced weights of Section 5 instead.
11. State that G is real symmetric and that L is real, so each term is D_r B_r^* A_k B_r with D_r >= 0.
12. Section 0 still says no referee pass has been done. Section 4 cites a Positivstellensatz from memory; delete it or cite it properly.

## 5. Lean 4 formalization

**Feasible as required:** all data are integers, and nothing calls for floating point, extra axioms, `sorry` or `native_decide`. I ran no Lean and did not check any Mathlib name below, so names and build times are unconfirmed.

### Traps when freezing `Statement.lean`
- **Norm.** Matrices have several norms in Mathlib. The statement must use the l2 operator norm explicitly. An entrywise or row-sum norm would give a different statement.
- **Natural numbers.** Write the constant with real casts, or as the cast of `Nat.descFactorial n 4`. Natural subtraction and `/` on naturals must not appear.
- **Distinctness.** Sum over injective maps `Fin 4 -> Fin n` (or `Fin 4 ↪ Fin n`), in the order i_1, i_2, i_3, i_4. Do not use 4-element subsets: they lose the factor 24 and the order.
- **Fields.** Stating it over `RCLike` covers real and complex matrices together. The case d = 0 is harmless.
- **Non-vacuity.** Use A_i = I/n with d >= 1. It also shows that the bound is attained.

### Modules
1. `Statement.lean`: definitions and the target only.
2. `Positivity.lean`: with n = s + 4, D_r >= 0 for each nonzero pivot. All follow from nonnegative coefficients, plus the short certificate of Section 2.
3. `GramFactor.lean`: L D L^T = G, entry by entry, with denominators cleared by hand.
4. `AlgebraicIdentity.lean`: the identity stated with **G**, not with L and D, for symbolic n.
5. `Solution.lean`: positivity of B^* A B, the slice inequality for both signs, scaling, and the norm step.

Keep items 3 and 4 separate. G has small entries, while L and D for L:A1_triv have reduced integer coefficients up to 7621001722994816. Mixing them would put those numbers into the noncommutative computation.

### Expected difficulty
- **Main cost:** the identity for symbolic n with sums over distinct indices. Express everything through P = sum A_i, Q = sum A_i^2 and sums such as sum A_i M A_i before comparing coefficients.
- **Second cost:** the L:A1_triv factorization, with a last pivot of degree 21/20. If `ring` is too slow there, this block is positive definite, so a rougher factorization with a diagonally dominant remainder may be tried.
- **No case split at n = 4.** Use these reduced weights for the four-index sum, with the factor w_k included:

| | k = 0 | each k >= 1 |
|---|---|---|
| U | (n-3) / (2n(n-1)(n-2)) | 1 / (2n(n-2)) |
| L | (2n^2-14n+25) / (2n(n-1)(n-2)(n-3)) | (2n^2-14n+25) / (2n(n-2)(n-3)^2) |

- **Zero pivots:** drop the fifth summand in U:A1_triv, U:A1_std and L:A1_std.
