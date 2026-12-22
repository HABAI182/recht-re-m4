# Referee report on step 16

**Verdict: PASS on every audited theorem, with two corrections to the write-up of Theorem C.**
Verifier: `src/s16_referee_verify.py` (standard library, numpy, sympy; no import from `src/`). It passes 122 of 122 checks in 8 s and exits 0. The list is in `s16_referee_checks.json`.

Labels: **[exact]** rational or symbolic computation; **[hand]** proof read and redone line by line; **[numeric]** floating point.
No literature search was made. Nothing here is a Lean result.

| Claim | Verdict | Basis |
|---|---|---|
| Lemma K, sharp constant (sqrt n + 1)/2 | PASS | hand + exact |
| k = 2 holds for n = 29..37 | PASS | exact, uses Lemma K |
| k = 2 fails at n = 50, 51, 52, 100, 2056 | PASS | exact |
| k = 2 fails for all n >= 52 | PASS, simplified below | hand + exact |
| Theorem C, 1 - rho_n = Theta(n^(-3/2)) | PASS after corrections C1, C2 | hand + exact |
| W_{5,5} <= I, so n_0^+(5) = 5 | PASS | exact |
| (8,9) and (8,10) upper failures, n_0^+(8) >= 11 | PASS | exact |
| Upper failure for m <= n < 3/(1 - cos(2 pi/m)) | PASS | hand + exact |

So k = 2 holds for n <= 37, fails for n >= 50, and is open for 38..49. The range n <= 28 rests on earlier certificates, which I did not recheck.

## 1. Lemma K

1. **Block form.** eta is an eigenvector of the Hermitian matrix P, so P is block diagonal and `<T>_eta = sum y_a + sum <xi_a, P' xi_a>`. Correct.
2. **`<xi_a, C_a xi_a> >= r_a^2/a_a`.** This is the Schur complement `C_a >= xi_a xi_a*/a_a`, valid for a_a > 0 over the complex numbers. C_a is a compression of A_a, so it is Hermitian PSD. If a_a = 0 then `A_a eta = 0` and the index contributes nothing.
3. **b != a part.** `sum_b zeta_b = 0` is the eta-perp part of `P eta = eta`. `<xi_a, zeta_a>` is real and at least `sqrt(e_a z_a)`, so the remaining terms sum to a real number at most `-sqrt(e_a z_a)`. The first Cauchy-Schwarz gives `|<xi_a, zeta_b>|^2 <= (|<xi_a,xi_b>|^2 + |C_b xi_a|^2) z_b`; only moduli enter, so complex inner products cause no trouble. The second uses `sum_{b != a} z_b = 1 - z_a`. Correct for z_a < 1.
4. **Minimisation.** The bound minus g(z) is the exact square `(y - z^{3/2})^2/(y(1-z))`, and the minimiser satisfies `z^{3/2} <= z`.
5. **Convexity.** `dg'/dq = (3+q)/(1+q)^3 > 0`, and g(0) = 0, so dropped indices do no harm. Jensen gives `n g(1/n) = 2/(sqrt n + 1)`.
6. **z_a = 1.** All other terms vanish, `zeta_a = 0` forces r_a = 0, and `<T>_eta >= 1`. Correct.
7. **Sharpness.** For the simplex with m = n, x = 1/sqrt n: P_std/P_eta = T_std/T_eta = 1/(sqrt n + 1) < 1, so eta is the top vector of both. Equality checked at n = 4, 9, 16 [exact].

Stress test [numeric]: 7,500 complex tuples (6,000 random, 1,500 near the extremal simplex, n = 2..10) plus local ascent for n = 2..8. No violation; the closest approach was 9e-11 below the bound. Every intermediate inequality was tested on all 7,500 tuples.

## 2. Certificates n = 29..37

For each of the nine files:
- the identity `n(n-1) - W = averaged SOS` has zero residual on all 168 word classes [exact];
- all 17 Gram blocks are PSD by exact LDL^T, after the stated kernel vectors were verified and pinned; the smallest pivot is 9.3e-12, at n = 37;
- `(2 c_K^2 - 1)^2 >= n`, which is `c_K >= sqrt((sqrt n + 1)/2)`, holds exactly. The slack is between 1.9e-5 and 5.6e-3.

My word counts agree with explicit expansion on 379 feature pairs. A Gram entry changed by 1e-12, a cut constant changed by 1e-6, or a wrong n breaks the identity. On random complex 3x3 tuples at n = 29 and 37 the full average over S_n agrees to 1.4e-15.

**Format note.** Each block carries a factor 1/|C_T|. The Ak blocks are averaged with one fixed k. The files should say so; the factors are positive, so the proof is unaffected.

## 3. Counterexamples

- n = 50, 51 (two files), 52, 100: every distinct matrix was rebuilt densely and is PSD by exact LDL^T. `mu I - T >= 0` holds by exact LDL^T on the full space and again by S_m reduction. The excesses are 4.577e-10, 1.868e-8, 3.185e-9, 1.224e-8 and 2.047e-5.
- n = 2056, rank 1: T was formed exactly and compared entry by entry with its S_m form. The excess is 3.171e-6. I did not run a 257-dimensional LDL^T; the eigenvalues follow from the S_m form.
- **All n >= 52.** The argument in 2.2 is correct. The family with x = 1/sqrt m works iff m > 49.

**A simpler uniform family [exact].** Take x = 9/(m+8), that is `v_b = e_b + (2/m) 1`, with N = 2, q = 1/2000 and p = 2n * 1001/1000. After the substitution m = 50 + t, the numerators and denominators of `T_phi - n Q_phi`, `T_phi - T_eta` and `T_phi - T_std` have coefficients of one sign only. This proves failure for every n >= 52 with one parameter choice and no limit argument. At m = 49 it fails, as it must.

## 4. Theorem C

Both bounds are correct. The write-up needs two repairs.

- **C1 (range of r).** The upper family does not exist for every r >= 1. At r = 1 (m = N = 1), T has a phi-eta entry. For odd r, N = r^2 is odd, so `+-` pairs cannot cancel that entry. Replace the signs by N-th roots of unity (complex Hermitian matrices); then the family works for all **r >= 2**. Alternatively use even r only. Then `T_phi > T_eta, T_std` holds for all r >= 2 [exact], and 1 - ratio = 54/(r^2(r+30)).
- **C2 (missing step).** With t = |P psi|, the report uses `T_psi <= sqrt(kappa) t` and `Q_psi >= t^2/n` but does not treat small t. One needs `1 - min(1, sqrt(kappa) t) + t^2/n >= 1/(kappa n)`. For sqrt(kappa) t < 1 the left side is decreasing in t because n kappa_n >= 2 for n >= 2. This gives `1 - rho_n >= 2/(n(sqrt n + 1))`. The case n = 1 is an equality.

For all n >= 8, padding with zeros and r = floor(sqrt(n/2)) gives `1 - rho_n <= 516 n^(-3/2)`.

## 5. W_{5,5} <= I

The identity has zero residual on all 51 classes. All 8 blocks have strictly positive exact pivots once the kernel is removed; the kernel is the feature vector at A_i = I/5. Twelve random complex 3x3 tuples agree to 7.2e-16. For n >= 6 the upper bound follows from the Lean theorem `RechtRe5.target_proof`. Hence **n_0^+(5) = 5**. The case n = 5 itself is not in Lean.

## 6. The S^(n-2,2) family

- (8,9) and (8,10): sum A_i = nI, all matrices PSD by exact LDL^T, and W 1 = lambda 1 with lambda = 1.368256 and 1.115024, computed by a subset recursion over all products [exact].
- I derived the recurrence again from the projector entries, symbolically in n and in the step number. In the JSON normalisation mu^2 = 2n e^2/((n-1)(n-2)) and the PSD condition is e^2 <= (1-beta)(n-2)/(n-3). The channel's version uses unit vectors w_il; both saturate at the same mu^2.
- The characteristic polynomial, the closed form of c_m and the saturation value (3 - beta n)/(n-3) are correct.
- **Sign step [hand].** For 2 pi/m < theta < 2 pi/(m-1), the distance from (m-1/2) theta to 2 pi is less than theta/2 < pi/2. So cos((m-1/2) theta) > cos(theta/2) > 0, and c_m > 1 because kappa^2 > 0.
- An exact violation was found at all 67 pairs (m,n) in the range for m = 7, 8, 9, 10, 12, 20. The bound exceeds 3m^2/(2 pi^2) since 1 - cos x < x^2/2. The range is empty for m = 5, 6.

Extra [exact]: with e = 0 the lower inequality at m = 8 fails for n = 8..13 (c_8 = -1.0374 at (8,13), beta = 1/20). So **n_0(8) >= 14**.

## 7. Lean recommendation for `AutoMath/WeakVarK2`

Use neither n = 52 nor n = 100. Formalise the uniform family of section 3 and prove: **for all n >= 52 and d >= n - 1, `WeakVarHolds n 2 d` is false.**

Work on R phi + R^m with m = n - 2 and 1 the all-ones vector:
- `A_b = phi phi^T + tau v_b v_b^T`, `v_b = e_b + (2/m) 1`, `tau^2 = 1001 m (m+2)/(4500 (m+8))`;
- `A_{+-} = w w^T`, `w = sqrt(1-q) phi +- sqrt(q/m) 1`, `q = 1/2000`.

Useful facts: `|v_b|^2 = (m+8)/m`, `sum_b v_b v_b^T = I + (8/m) J`, P and T have the form `t phi phi^T + alpha I + beta J`. The bound `T <= T_phi I` needs only `(sum x_i)^2 <= m |x|^2`. Three polynomial inequalities in m remain, each with coefficients of one sign in m - 50. No dense matrix or `decide` is needed.

If a single n is preferred, use n = 52 (d = 51, all rational). The rational witnesses at n = 50 and 51 can be added later to reach n >= 50; they need a 2x2 block because phi is no longer an eigenvector.

## 8. m = 8 pruned L9 probe [numeric]

Tables build in 1.3 s, and 32 solves take 14 s on 8 processes. Script: `src/m8_pruned_l9_probe.py`; data: `s16_m8_pruned_l9_probe.json`. It uses `ncsos_lib` and is not independent.

| Case | P0 (max block 30) | P1 (max block 44) | Known attained value |
|---|---|---|---|
| (8,14) lower | 0.98475 | 0.9847 | 0.984755 |
| (8,15) lower | 0.94187 | 0.9418 | 0.941868 |
| (8,11) upper | 1.00000 | 1.00000 | 1 |
| (8,12) upper | 1.00000 | 1.00000 | 1 |

- **P0 is enough at all four points, and the values match the attained ones.** Together with the exact failures this suggests n_0(8) = 14 and n_0^+(8) = 11. Only the lower bounds >= 14 and >= 11 are proved; no exact certificate was attempted, and other n were not solved.
- Sizes confirmed: P0 has 1,795 Gram entries and 1,301 equalities; P1 has 2,996 and 2,070. The reduced counts 583 and 1,352 were not checked; I did not eliminate G_k^44.
- Moment scaling decides success. With n^-(number of letters) the solver stalls at 1e-3 to 1e-5; use n^-(word length) or the geometric mean. Most runs still end as `AlmostSolved`, and P1 falls up to 1e-4 below attained values.
- The first run was discarded: a shortcut in my table builder failed the self-test. The numbers above come from the corrected build, which passes.

**Next step for m = 8:** exact rounding with P0 at (8,14) lower and (8,11) upper, then a uniform certificate in n.
