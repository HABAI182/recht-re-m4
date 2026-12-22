# Step 1 Blueprint - Recht-Re, m = 4

## 0. Result and honest status

**An explicit rational-in-n noncommutative SOS certificate proves both (U4) and (L4) for ALL n >= 4 and all dimensions d.**
It was found by SDP, rounded to exact rationals, and checked in exact arithmetic (`src/verify_cert.py`). No floating point enters the final check.

What has NOT been done:
- No independent (hostile) referee pass and no Lean formalization.
- **No literature search**: WebSearch was denied in this session. Novelty is unverified. Do not advertise "first proof" before a search.
- The contract says "open even for n = 4". Zhao's introduction (`papers/2612.13728_src/sections/introduction.tex`) says Lai-Lim's computation already verified (m,n) = (4,4) and (4,5), and that the *general* m = 4 case is open. The contract wording should be corrected.

## 1. Theorem and proof

Let A_1..A_n >= 0 with A_1+...+A_n <= I, A_0 := I - (A_1+...+A_n) >= 0, c_n = n(n-1)(n-2)(n-3)/n^4, eps = +1 (U4) or -1 (L4).

For k in {0,...,n} let O_k = {1..n}\{k}, N_k = |O_k| (N_0 = n, N_k = n-1 for k >= 1), w_0 = 1, w_k = 1/n for k >= 1. Vectors of words ("types"; 1 = the special letter A_k, other letters are distinct and range over O_k):
- trivial: `''` = I, `a` = sum_x A_x, `1a` = sum_x A_k A_x, `a1` = sum_x A_x A_k, `ab` = sum_{x != y} A_x A_y
- standard, for each x in O_k: `x` = A_x, `1x` = A_k A_x, `x1` = A_x A_k, `xy` = sum_{y != x} A_x A_y, `yx` = sum_{y != x} A_y A_x; a hat means "minus the mean over x in O_k"
- two-row: f_{xyzw} = (A_x-A_z)(A_y-A_w) + (A_y-A_w)(A_x-A_z)

**Identity.** With the Gram matrices G of Section 2 (block A0 for k = 0, block A1 for k >= 1):

    c_n I - eps S_4 = sum_{k=0}^n w_k [ sum_{ij} Gtriv_ij e_i^* A_k e_j
                      + 1/(N_k-1) sum_{x in O_k} sum_{ij} Gstd_ij ê_i(x)^* A_k ê_j(x)
                      + q_k/(N_k)_4 sum_{x,y,z,w in O_k distinct} f_{xyzw}^* A_k f_{xyzw} ]     (last term absent if N_k < 4)

Since A_k >= 0 and every G is PSD (q_k >= 0), the right side is >= 0. Hence -c_n I <= S_4 <= c_n I. Scaling by ||A_1+...+A_n|| gives Recht-Re for m = 4. (Zero sum is trivial.) The argument is dimension-free.

**Exact checks passed** (`workspace/logs/verify_cert_U.log`, `verify_cert_L.log`):
1. Linear identities for all 30 word patterns (S_n-orbits up to reversal, length <= 5), symbolic in n. Both sides are S_n-invariant and self-adjoint, so this is the full identity.
2. Brute-force expansion in the free algebra with `Fraction`s, using none of the orbit-counting code, for n = 4, 5, 6: exact equality, both signs.
3. PSD for all real n >= 4: leading principal minors, written in s = n-4, have nonnegative coefficients and positive constant term. One exception, the 2x2 minor of L:A0_triv, is certified by exact Sturm root counting.
4. Forced kernels, removed exactly before taking minors: (0,1,-1,1,-1) for A1_std (both signs), and (1, (n-1)/n, (n-1)/n^2, (n-1)/n^2, (n-1)(n-2)/n^2) for U:A1_triv, i.e. the point A_i = I/n where U4 is tight. A symmetric G with G v = 0, v_j != 0, and PD after deleting index j is PSD.
5. Both sides also agree to <= 2e-14 on random complex PSD tuples with nonzero A_0, n = 4, 5, 7, 9 (`verify_numeric.log`).

## 2. The certificate (also `workspace/certificate_exact.json`; free coefficients in `cert_U.json`, `cert_L.json`)

### U4 (eps = +1)

**`A0_triv`**, basis `['', 'ab']` (upper triangle, row by row)

- row 1: `(n - 3)*(n - 2)*(n - 1)/n**3` ; `(n**2 - 6*n + 11)/(2*n**2)`
- row 2: `(2*n - 7)/n`

**`A0_std`**, basis `['xy', 'yx']` (upper triangle, row by row)

- row 1: `3*n - 11` ; `(n - 2)*(n**3 + n**2 - 20*n + 10)/(2*n**3)`
- row 2: `2*(n - 1)*(3*n**3 - 11*n**2 + 25*n - 10)/n**3`

**`A0_sym2`**, basis `['sym2']` (upper triangle, row by row)

- row 1: `(n - 3)**2/2`

**`A1_triv`**, basis `['', 'a', '1a', 'a1', 'ab']` (upper triangle, row by row)

- row 1: `(n - 3)*(n - 2)*(n - 1)/n**2` ; `-(n**2 - 6*n + 11)/(2*n)` ; `(n**2 - 6*n + 11)/(2*n)` ; `-(2*n - 5)*(2*n - 3)/(2*n)` ; `-(n**3 - 7*n**2 + 11*n - 4)/(2*n*(n - 2))`
- row 2: `2*(n - 3)*(n - 2)/(n - 1)` ; `-(5*n**2 - 24*n + 25)/(2*(n - 1))` ; `(2*n + 1)/(2*(n - 1))` ; `-(3*n**3 - 19*n**2 + 39*n - 24)/(2*(n - 2)*(n - 1))`
- row 3: `(5*n**2 - 24*n + 25)/(n - 1)` ; `(5*n**5 - 43*n**4 + 110*n**3 - 144*n**2 + 120*n - 40)/(2*n**2*(n - 1)**2)` ; `(4*n**5 - 29*n**4 + 75*n**3 - 72*n**2 + 50*n - 20)/(2*n**2*(n - 1)**2)`
- row 4: `(8*n**5 - 52*n**4 + 155*n**3 - 239*n**2 + 160*n - 40)/(n**2*(n - 1)**2)` ; `(4*n**5 - 35*n**4 + 109*n**3 - 216*n**2 + 190*n - 60)/(2*n**2*(n - 1)**2)`
- row 5: `(2*n**3 - 7*n**2 + 10*n - 20)/n**2`

**`A1_std`**, basis `['x', '1x', 'x1', 'xy', 'yx']` (upper triangle, row by row)

- row 1: `(3*n**3 - 17*n**2 + 36*n - 26)/n` ; `-(5*n**4 - 29*n**3 + 65*n**2 - 60*n + 20)/n**2` ; `-(7*n**2 - 42*n + 62)/2` ; `-n**2 + 10*n - 19` ; `-(5*n**4 - 36*n**3 + 106*n**2 - 120*n + 40)/(2*n**2)`
- row 2: `2*(5*n**4 - 29*n**3 + 65*n**2 - 60*n + 20)/n**2` ; `(9*n**5 - 59*n**4 + 100*n**3 + 22*n**2 - 120*n + 40)/(2*n**2*(n - 1))` ; `(n**5 - 11*n**4 + 12*n**3 + 70*n**2 - 120*n + 40)/(2*n**2*(n - 1))` ; `2*(3*n**4 - 19*n**3 + 53*n**2 - 60*n + 20)/n**2`
- row 3: `(7*n**3 - 45*n**2 + 82*n - 36)/(n - 1)` ; `(3*n**3 - 21*n**2 + 38*n - 12)/(n - 1)` ; `(n**5 - 11*n**4 + 12*n**3 + 70*n**2 - 120*n + 40)/(2*n**2*(n - 1))`
- row 4: `(3*n**3 - 17*n**2 + 26*n - 4)/(n - 1)` ; `(n**5 - 3*n**4 - 12*n**3 + 86*n**2 - 120*n + 40)/(2*n**2*(n - 1))`
- row 5: `2*(3*n**4 - 17*n**3 + 49*n**2 - 60*n + 20)/n**2`

**`A1_sym2`**, basis `['sym2']` (upper triangle, row by row)

- row 1: `(n - 4)*(n - 3)*(n - 1)/2`

### L4 (eps = -1)

**`A0_triv`**, basis `['', 'ab']` (upper triangle, row by row)

- row 1: `(n - 3)*(n - 2)*(n - 1)/n**3` ; `(9*n**2 - 137)/(16*n**2)`
- row 2: `(8*n - 27)/(8*n)`

**`A0_std`**, basis `['xy', 'yx']` (upper triangle, row by row)

- row 1: `(11*n - 32)/8` ; `-(n**2 + 56*n - 288)/(8*n)`
- row 2: `(83*n**3 - 252*n**2 - 60*n - 212)/(8*n**2)`

**`A0_sym2`**, basis `['sym2']` (upper triangle, row by row)

- row 1: `(2*n**2 - 14*n + 25)/2`

**`A1_triv`**, basis `['', 'a', '1a', 'a1', 'ab']` (upper triangle, row by row)

- row 1: `(n - 3)*(n - 2)*(n - 1)/n**2` ; `-(9*n**2 - 137)/(16*n)` ; `(9*n**2 - 137)/(16*n)` ; `-(44*n**2 - 187*n + 139)/(16*n)` ; `1/4`
- row 2: `(9*n**2 + 40*n - 276)/(8*n)` ; `-(19*n**5 - 95*n**4 + 330*n**3 - 999*n**2 + 516*n - 212)/(16*n**2*(n - 1)**2)` ; `(2*n**5 - 7*n**4 + 396*n**3 - 2903*n**2 + 5056*n + 636)/(16*n**2*(n - 3)*(n - 1))` ; `(12*n**6 - 102*n**5 + 113*n**4 + 1373*n**3 - 4446*n**2 + 2660*n + 1272)/(16*n**2*(n - 3)*(n - 2)*(n - 1)**2)`
- row 3: `(19*n**5 - 95*n**4 + 330*n**3 - 999*n**2 + 516*n - 212)/(8*n**2*(n - 1)**2)` ; `(7*n**5 - 191*n**4 + 838*n**3 - 939*n**2 + 728*n - 212)/(8*n**2*(n - 1)**2)` ; `(8*n**5 - 53*n**4 + 242*n**3 - 711*n**2 + 516*n - 212)/(8*n**2*(n - 1)**2)`
- row 4: `(91*n**5 - 459*n**4 + 710*n**3 - 1091*n**2 + 940*n - 212)/(8*n**2*(n - 1)**2)` ; `(8*n**5 - 125*n**4 + 462*n**3 - 651*n**2 + 728*n - 212)/(8*n**2*(n - 1)**2)`
- row 5: `(8*n**3 - 27*n**2 + 92*n - 212)/(8*n**2)`

**`A1_std`**, basis `['x', '1x', 'x1', 'xy', 'yx']` (upper triangle, row by row)

- row 1: `(n - 2)*(n - 1)*(44*n - 139)/(8*n)` ; `-(147*n**4 - 930*n**3 + 1692*n**2 - 892*n + 424)/(16*n*(n - 1))` ; `-(9*n**4 - 113*n**3 + 532*n**2 - 1102*n + 852)/(2*n*(n - 3))` ; `-(n**3 - 20*n**2 + 103*n - 142)/n` ; `-(91*n**5 - 779*n**4 + 2298*n**3 - 2720*n**2 + 1500*n - 1272)/(16*n*(n - 3)*(n - 1))`
- row 2: `(147*n**4 - 930*n**3 + 1692*n**2 - 892*n + 424)/(8*n*(n - 1))` ; `(63*n**3 - 566*n**2 + 1648*n - 1376)/(8*(n - 1))` ; `-(n - 4)*(n**3 + 119*n**2 - 598*n + 632)/(8*(n - 3)*(n - 1))` ; `(83*n**5 - 731*n**4 + 2210*n**3 - 2672*n**2 + 1500*n - 1272)/(8*n*(n - 3)*(n - 1))`
- row 3: `(75*n**3 - 566*n**2 + 1312*n - 800)/(8*(n - 1))` ; `(n - 4)*(11*n**3 - 107*n**2 + 310*n - 200)/(8*(n - 3)*(n - 1))` ; `-(n - 4)*(n**3 + 119*n**2 - 598*n + 632)/(8*(n - 3)*(n - 1))`
- row 4: `(11*n**5 - 120*n**4 + 551*n**3 - 1382*n**2 + 1824*n - 800)/(8*(n - 3)**2*(n - 1))` ; `-(n**5 + 48*n**4 - 779*n**3 + 3974*n**2 - 8304*n + 5984)/(8*(n - 3)**2*(n - 1))`
- row 5: `(83*n**6 - 916*n**5 + 3763*n**4 - 7030*n**3 + 6220*n**2 - 4172*n + 3816)/(8*n*(n - 3)**2*(n - 1))`

**`A1_sym2`**, basis `['sym2']` (upper triangle, row by row)

- row 1: `(n - 4)*(n - 1)*(2*n**2 - 14*n + 25)/(2*(n - 3))`

## 3. arXiv:2612.13728 and the m = 5 calibration

- Zhao disproves Zhang's stronger blockwise bound (violation factor 1+sqrt 2), not Recht-Re. Our library reproduces S = -I/16 for that quadruple, so R_- = 2/3.
- Calibration PASSED. GPU at n = m = 5 finds explicit violations, all on the **lower** side (-lambda_min); R_+ stays at 1.
  Best 1.20336 (complex, d = 4, rank 2); d = 3 complex 1.20323; d = 2 complex rank 1 already 1.03414; best real found 1.06033 (d = 4 and 5). d >= 5 complex was cut off by the time budget.
- The exact SDP optimum at n = m = 5 is 1.2054062. For m = 5 and n = 6, 7, 8 the lower ratio is 0.93498, 0.79138, 0.70311 (no violation).

## 4. Path A (counterexample search): none, and now excluded by the proof

SDP optima divided by c_n. The degree-2 multipliers are the ones for which the convex Positivstellensatz is exact (recalled from memory, citation to be verified). The proof in Section 1 does not depend on that exactness.

| n | sup R_+ | sup R_- | best GPU R_- |
|---|---|---|---|
| 4 | 1 | 0.9364425 | 0.9364414 (d=5, real) |
| 5 | 1 | 0.6686238 | 0.66035 |
| 6 | 1 | 0.5488000 | 0.50934 |
| 7 | 1 | 0.4815841 | 0.40171 |
| 8 | 1 | 0.4387747 | 0.38378 |
| 10 | 1 | 0.3875665 | 0.33992 |
| 12 | 1 | 0.3580958 | 0.31378 |
| 16 | 1 | 0.3255915 | 0.28346 |
| 24 | 1 | 0.2971529 | 0.24925 |
| 40 | 1 | 0.2768883 | 0.20702 |
| 1000 | 1 | 0.2510028 | - |

- Full (n,d,r,R/C) tables: `logs/gpu_n4.log`, `gpu_mid.log`, `gpu_big.log`, `gpu_seeds.log`. For n >= 5 the runs were short (about 0.6 s per configuration) and are under-converged. They are lower bounds only; the SDP column is the reliable one.
- No configuration or adversarial seed (Zhao, SIC, MUB, ETF 3x4 and 3x7, roots of unity, m = 5 optimum) exceeded 1. Block-triangular seeds and n = 4 rank-1 beyond the listed d were not run separately.
- At n = 4, R_- = 0.93644 already occurs at d = 3, rank 2, real. Rank-1 d = 2 complex reaches 0.91232.
- R_+ = 1 is not attained only by equal matrices: A_i = (1/n) (+) B_i with sum B_i <= I also gives equality (direct sum). Extremizers were not classified further.

**Strengthenings tested numerically** (`logs/gpu_loewner.log`):
- Loewner c_n P^4 -+ S_4 >= 0 is **false** for both signs (n = 4, d = 3: violations 0.2505 and 0.3692, relative to c_n||P||^4). So the homogeneous form with A_0 is false too (take A_0 = 0).
- |Tr S_4| <= c_n Tr P^4: no violation found (sup ratios 1.0000 and 0.8889). Not proved.
- Slice Loewner with sum A_i <= I: true; this is the theorem.

## 5. Path B: how the certificate was found

- Work directly in A_0..A_n with weights A_k and multipliers of degree <= 2 (no square roots X_i needed). S_n-reduction gives blocks 4,4,1,1 (A_0) and 8,6,1,1 (A_1), independent of n, with entries polynomial in n.
- Multipliers of degree <= 1 plus plain squares are infeasible; degree 2 is needed.
- Greedy elimination leaves the same 16 words for both signs, none containing a repeated letter.
- The exact solution space then has 5 (U) and 9 (L) free parameters; a low-degree Laurent ansatz in n was solved jointly on a grid up to n = 10^5 and rounded.
- With the 16-word basis the best lower ratio at n = 4 is 0.98191, so L4 at n = 4 is the tight spot (margin about 2%).

## 6. Step 2 plan

1. Two independent hostile reviews, ideally with a verifier that reads only `certificate_exact.json` and shares no code with `src/`.
2. Literature search for prior m = 4 results; verify the Lai-Lim and Positivstellensatz citations online.
3. Lean 4: main work is the identity for symbolic n (Finset sums over distinct indices). Suggested route: write every sum in terms of P, sum A_i^2, sum A_i M A_i and so on, then prove PSD through explicit LDL^T factors with polynomial positivity in s = n-4.
4. Optional: search for a sparser certificate that is readable by hand.

Reproduce: `python src/center.py`, `python src/roundcert.py U 0.6 0.5`, `python src/roundcert.py L 0.3 0.4`, then `python src/verify_cert.py U` and `python src/verify_cert.py L` in parallel.
