# Step 5 Blueprint - Recht-Re first inequality, m = 5

## 0. Result and status

**Outcome A. One explicit rational-in-n certificate per sign proves the m = 5 inequality for ALL n >= 6 and all dimensions d.** It does not use Zhong's theorem. With the exact counterexample at n = 5 (Section 4), the inequality for m = 5 (n >= 5) holds if and only if n >= 6.

Done: exact construction, and an exact check by a verifier that shares no code with the generator.
Not done:
- No hostile referee pass by a separate session. The verifier was written in the same session as the certificate.
- No Lean formalization.
- **No literature search.** WebSearch was denied. The comparison in Section 5 uses only the paper sources in `papers/`. Make no priority claim until a search is done.

## 1. Theorem and proof

Let A_1..A_n >= 0 with sum <= I, A_0 = I - sum A_i, c = n(n-1)(n-2)(n-3)(n-4)/n^5, eps = +1 (U5) or -1 (L5). S_5 is the sum over distinct 5-tuples.

For k in {0..n}: O_k = {1..n} minus k, N = |O_k|, w_0 = 1, w_k = 1/n (k >= 1). The words are the 16 words of the m = 4 proof (letter 1 is A_k, other letters are distinct in O_k).

    c I - eps S_5 = sum_k w_k [ sum_ij Gtriv_ij e_i^* A_k e_j
                    + 1/(N-1) sum_(x in O_k) sum_ij Gstd_ij h_i(x)^* A_k h_j(x)      (h = e(x) minus its mean over x)
                    + q_k/(N)_4 sum_(x,y,z,w distinct in O_k) f^* A_k f ],   f = (A_x-A_z)(A_y-A_w)+(A_y-A_w)(A_x-A_z)

Every G is PSD and every q_k > 0 for n >= 6, so the right side is >= 0. Hence -cI <= S_5 <= cI. Replacing A_i by A_i/||A_1+...+A_n|| gives the norm inequality (the zero sum is trivial).

PSD argument: a symmetric G with G v = 0, v_j != 0, and G positive definite after deleting index j, is PSD. Kernels used: (0,1,-1,1,-1) for A1_std (both signs, deleted index 4) and (1, (n-1)/n, (n-1)/n^2, (n-1)/n^2, (n-1)(n-2)/n^2) for U:A1_triv (deleted index 0). The second is the equality point A_i = I/n.

## 2. Exact checks (all passed; logs `m5_verify_final.log`, `m5_cert_U_v1.log`, `m5_cert_L_v2.log`)

| check | method | result |
|---|---|---|
| identity, symbolic n | generator: 30 orbits up to reversal (`m5_cert.py`) | exact |
| identity, symbolic n | independent: coefficient of each of the 76 word patterns of length <= 5, no reversal reduction (`m5_verify_cert.py`) | exact |
| identity, n = 6, 7, 8 | independent brute-force free-algebra expansion with Fractions | exact |
| PSD, all real n >= 6 | leading minors in s = n - 6: all numerator coefficients >= 0 with positive constant term, denominators of one sign; no Sturm counting needed | exact |
| LDL^T | L D L^T = G recomputed from `m5_ldlt_exact.json` | exact |
| negative control | the L Gram matrices are not PSD at n = 5, as they must be | confirmed |
| random complex PSD tuples with A_0 != 0 | n = 6, 7, 8, 10; both sides compared in floating point | error <= 8.0e-15 |

## 3. Landscape

SDP optimum divided by c_n, using all multipliers of degree <= 2. These columns are floating point (accuracy about 1e-7). GPU values are lower bounds from explicit matrices.

| n | c_n | sup R_+ | sup R_- | best GPU R_- |
|---|---|---|---|---|
| 5 | 0.038400 | 1.0000000 | 1.2054062 | 1.20336 (Step 1) |
| 6 | 0.092593 | 1.0000000 | 0.9349843 | 0.93498438 (d=6 and 8, r=4) |
| 7 | 0.149938 | 1.0000000 | 0.7913800 | 0.79137997 (d=8, r=4) |
| 8 | 0.205078 | 1.0000000 | 0.7031139 | - |
| 9 | 0.256059 | 1.0000000 | 0.6436361 | - |
| 10 | 0.302400 | 1.0000000 | 0.6009468 | - |
| 11 | 0.344239 | 1.0000000 | 0.5688674 | - |
| 12 | 0.381944 | 1.0000000 | 0.5439049 | - |
| 13 | 0.415952 | 1.0000000 | 0.5239413 | - |
| 14 | 0.446689 | 1.0000000 | 0.5076194 | - |
| 15 | 0.474548 | 1.0000000 | 0.4940308 | - |
| 16 | 0.499878 | 1.0000000 | 0.4825449 | - |
| 17 | 0.522982 | 1.0000000 | 0.4727106 | - |
| 18 | 0.544124 | 1.0000000 | 0.4641969 | - |
| 20 | 0.581400 | 1.0000001 | 0.4501960 | - |
| 25 | 0.652861 | 1.0000001 | 0.4264057 | - |
| 50 | 0.813604 | 1.0000001 | 0.3836968 | - |
| 100 | 0.903450 | 1.0000001 | 0.3644960 | - |
| 1000 | 0.990035 | 1.0000002 | 0.3483066 | - |

- Upper side: sup R_+ = 1 at every n tested, attained at A_i = I/n. No hidden violation. GPU gives 1.0000000 at n = 6; at n = 7 a short run reached 0.99999.
- Lower side: decreasing in n on the tested grid, < 1 from n = 6 on. The tight case is n = 6, margin 6.5%.
- The GPU search matches the SDP at n = 6 and n = 7. It needed d >= 6, r = 4 there; d <= 5 stalls at 0.9033 for n = 6.
- The 16-word basis reaches the full lower optimum at the five n checked (6, 7, 8, 12, 40). Dropping one more word is possible for each sign (U: A1_sym2, L: `ab` in A0_triv), but the 16-word shape is kept so the m = 4 Lean code can be reused.

## 4. Exact counterexample at n = 5 (`m5_n5_exact_witness.json`)

A_i = v_i v_i^* in dimension 2, with v = (-3-2i, -2+i), (2-3i, 2-i), (1-i, 3+3i), (-2-3i, 2+i), (-1-2i, -2+3i).
Then A_1+...+A_5 = 46 I exactly, and S_5 = [[-7615392, -311296-289376i], [-311296+289376i, -7700128]].
Exact rational arithmetic gives det(S_5 + (120/5^5) 46^5 I) < 0, so -lambda_min(S_5) > c_5 ||P||^5. The ratio is 1.022242. The SDP optimum 1.205406 agrees with the value 144.6488/120 in Lai-Lim's table (`papers/2006.01510_src/x/arXiv.tex`).

## 5. Comparison with Zhong, arXiv:2610.04874 (read from the local source)

- His hypotheses: PSD matrices with sum <= n I; both bounds hold if n >= 2 ceil(m/2)^2. For m = 5 this is n >= 18. His other criterion, n sin^2(pi/(2m)) >= ceil(m/2) - 1, gives only n >= 21. His lower-bound theorem needs n >= 4 m^2 = 100.
- So his stated theorems leave n = 6..17. The certificate here covers these and everything above.
- **Caveat for any novelty claim:** his sufficient positivity condition (eq. `tar`), evaluated numerically for m = 5, holds already for n >= 11 and fails for n = 6..10 (`logs/m5_zhong_range.log`; floating point, tested to n = 24, smallest eigenvalue is 0 up to rounding from n = 11). His method would therefore probably give n = 11..17 with little work. The cases his method does not reach are n = 6..10.
- His theorem covers all m; this certificate covers only m = 5.

## 6. How it was found

1. Randomised greedy elimination of words: 7 of 8 runs for each sign end inside the 16 words of m = 4.
2. The same two kernels are forced. This leaves 5 (U) and 9 (L) free parameters, as for m = 4.
3. The m = 4 substitution fails, because the length-5 target shifts one entry by O(n). The correct one, read off from A1s_11, is A1t_44 = n A0t_11 - eps n(n-3)(n-4)/((n-1)(n-2)) + W/n.
4. A Laurent ansatz was solved jointly on 28 grid points in [6, 10^5] (non-integers included near 6) and rounded greedily. All 10 rounding runs gave valid certificates; the shortest pair (U_v1, L_v2) was kept.

## 7. Lean 4 effort

The m = 4 development has 2367 lines. Same words, blocks, kernels and weights, so most of it carries over:

| part | change |
|---|---|
| Certificate, Positivity | regenerate with `gen_cert.py` / `gen_pos.py` adapted to s = n - 6. All minors have nonnegative coefficients, so `positivity` should suffice; degrees are higher (up to 21 in the minors) |
| Blocks, SumIdentities, positivity part of Solution | reuse; 4 <= N already follows from 6 <= N |
| length-4 words | the target becomes 0 instead of -eps S_4, so this gets easier |
| length-5 words | new target: for each k, -eps D_k with D_k = sum over distinct a,b,c,d in O_k of A_a A_b A_k A_c A_d, plus the lemma sum_k D_k = S_5 |
| distinct 5-tuples | the new hard lemma: inclusion-exclusion for D_k only (4 indices around a fixed middle letter), and the reindexing of `Fin 5` embeddings |
| Statement | new frozen file for m = 5, with optional negation at n = 5 from the witness above |

Main risk: `match_scalars` / `field_simp` / `ring` time on the length-5 identity (the m = 4 version already needs 4,000,000 heartbeats). Subjective estimate of success: 0.9.

## 8. Ceiling

- The result settles m = 5 for the first inequality only. It says nothing about the second Recht-Re inequality or m >= 6.
- For m = 6, words have length 6, so degree-2 multipliers of the form g^* A_k g no longer suffice; the basis must grow.
- The certificate is short but not hand-checkable. The value is a sharp threshold with a self-contained, machine-checkable proof.

## 9. The certificate

Full data: `m5_certificate_exact.json`. Free coefficients: `m5_cert_U.json`, `m5_cert_L.json`.

### U5 (eps = +1)

**`A0_triv`**, basis `['', 'ab']`

- row 1: `(n - 4)*(n - 3)*(n - 2)*(n - 1)/n**4` ; `(n**3 - 11*n**2 + 46*n - 60)/(2*n**3)`
- row 2: `(3*n**2 - 22*n + 36)/n**2`

**`A0_std`**, basis `['xy', 'yx']`

- row 1: `(4*n**2 - 37*n + 96)/n` ; `-(5*n**5 - 40*n**4 + 12*n**3 + 320*n**2 - 468*n + 234)/(2*n**4)`
- row 2: `(n - 1)*(11*n**4 - 12*n**3 - 320*n**2 + 468*n - 234)/n**4`

**`A0_sym2`**, basis `['sym2']`

- row 1: `n**2 - 11*n + 33`

**`A1_triv`**, basis `['', 'a', '1a', 'a1', 'ab']`

- row 1: `(n - 4)*(n - 3)*(n - 2)*(n - 1)/n**3` ; `-(n**3 - 11*n**2 + 46*n - 60)/(2*n**2)` ; `(n**3 - 11*n**2 + 46*n - 60)/(2*n**2)` ; `-(6*n**4 - 47*n**3 + 39*n**2 + 276*n - 180)/(2*n**2*(n - 3))` ; `-(n**5 - 15*n**4 + 60*n**3 + 34*n**2 - 510*n + 360)/(2*n**2*(n - 3)*(n - 2))`
- row 2: `2*(n - 4)*(n - 3)*(n - 2)/(n*(n - 1))` ; `-(7*n**3 - 61*n**2 + 162*n - 132)/(2*n*(n - 1))` ; `(21*n**3 - 227*n**2 + 696*n - 396)/(2*n*(n - 3)*(n - 1))` ; `-(3*n**5 - 41*n**4 + 236*n**3 - 782*n**2 + 1422*n - 792)/(2*n*(n - 3)*(n - 2)*(n - 1))`
- row 3: `(7*n**3 - 61*n**2 + 162*n - 132)/(n*(n - 1))` ; `(n**6 - 36*n**5 + 214*n**4 - 100*n**3 - 844*n**2 + 1170*n - 468)/(2*n**3*(n - 1)**2)` ; `(6*n**6 - 59*n**5 + 220*n**4 - 408*n**3 - 56*n**2 + 468*n - 234)/(2*n**3*(n - 1)**2)`
- row 4: `(14*n**6 - 68*n**5 - 209*n**4 + 1302*n**3 - 2146*n**2 + 1638*n - 468)/(n**3*(n - 1)**2)` ; `(6*n**6 - 73*n**5 + 192*n**4 + 400*n**3 - 1632*n**2 + 1872*n - 702)/(2*n**3*(n - 1)**2)`
- row 5: `2*(n**6 - 12*n**5 + 53*n**4 - 91*n**3 - 71*n**2 + 351*n - 234)/(n**3*(n - 2)*(n - 1))`

**`A1_std`**, basis `['x', '1x', 'x1', 'xy', 'yx']`

- row 1: `(5*n**4 - 44*n**3 + 73*n**2 + 164*n - 222)/(n*(n - 3))` ; `-(19*n**5 - 122*n**4 - 32*n**3 + 1108*n**2 - 1170*n + 468)/(2*n**3)` ; `-(3*n**3 - 40*n**2 + 176*n - 213)/(n - 3)` ; `n**2 - 9*n + 17` ; `-(11*n**6 - 75*n**5 - 106*n**4 + 1732*n**3 - 4494*n**2 + 3978*n - 1404)/(2*n**3*(n - 3))`
- row 2: `(19*n**5 - 122*n**4 - 32*n**3 + 1108*n**2 - 1170*n + 468)/n**3` ; `(11*n**6 - 142*n**5 + 612*n**4 - 824*n**3 + 1108*n**2 - 1170*n + 468)/(2*n**3*(n - 1))` ; `-(5*n**7 - 49*n**6 + 50*n**5 + 724*n**4 - 2524*n**3 + 4494*n**2 - 3978*n + 1404)/(2*n**3*(n - 3)*(n - 1))` ; `(11*n**6 - 75*n**5 - 106*n**4 + 1732*n**3 - 4494*n**2 + 3978*n - 1404)/(n**3*(n - 3))`
- row 3: `3*(4*n**3 - 47*n**2 + 174*n - 152)/(n - 1)` ; `(4*n**4 - 65*n**3 + 401*n**2 - 1054*n + 840)/((n - 3)*(n - 1))` ; `-(5*n**7 - 49*n**6 + 50*n**5 + 724*n**4 - 2524*n**3 + 4494*n**2 - 3978*n + 1404)/(2*n**3*(n - 3)*(n - 1))`
- row 4: `(5*n**5 - 79*n**4 + 519*n**3 - 1763*n**2 + 3058*n - 1992)/((n - 3)**2*(n - 1))` ; `-3*(n**8 - 20*n**7 + 117*n**6 - 138*n**5 - 936*n**4 + 3670*n**3 - 5820*n**2 + 4446*n - 1404)/(2*n**3*(n - 3)**2*(n - 1))`
- row 5: `(12*n**7 - 109*n**6 + 41*n**5 + 2466*n**4 - 10218*n**3 + 17460*n**2 - 13338*n + 4212)/(n**3*(n - 3)**2)`

**`A1_sym2`**, basis `['sym2']`

- row 1: `(n - 4)*(n - 1)*(7*n**2 - 85*n + 264)/(8*(n - 3))`

### L5 (eps = -1)

**`A0_triv`**, basis `['', 'ab']`

- row 1: `(n - 4)*(n - 3)*(n - 2)*(n - 1)/n**4` ; `0`
- row 2: `5/32`

**`A0_std`**, basis `['xy', 'yx']`

- row 1: `7*(n - 4)/4` ; `21/8`
- row 2: `7*(n - 1)*(2*n - 3)/(4*n)`

**`A0_sym2`**, basis `['sym2']`

- row 1: `(2*n**2 - 18*n + 41)/2`

**`A1_triv`**, basis `['', 'a', '1a', 'a1', 'ab']`

- row 1: `(n - 4)*(n - 3)*(n - 2)*(n - 1)/n**3` ; `0` ; `0` ; `-(55*n**2 - 308*n + 364)/(32*n)` ; `-(8*n**2 - 79*n + 182)/(32*n)`
- row 2: `(n - 4)/2` ; `-(61*n**3 - 285*n**2 + 168*n - 168)/(64*n*(n - 1))` ; `-(5*n**4 - 148*n**3 + 1311*n**2 - 3544*n + 504)/(64*n*(n - 3)*(n - 1))` ; `-(5*n**5 - 86*n**4 + 631*n**3 - 2334*n**2 + 4216*n - 1008)/(64*n*(n - 3)*(n - 2)*(n - 1))`
- row 3: `(61*n**3 - 285*n**2 + 168*n - 168)/(32*n*(n - 1))` ; `(5*n**4 - 94*n**3 + 509*n**2 - 504*n + 168)/(32*n*(n - 1)**2)` ; `(5*n**4 - 66*n**3 + 313*n**2 - 336*n + 168)/(32*n*(n - 1)**2)`
- row 4: `(117*n**4 - 514*n**3 + 733*n**2 - 672*n + 168)/(32*n*(n - 1)**2)` ; `(5*n**4 - 122*n**3 + 369*n**2 - 504*n + 168)/(32*n*(n - 1)**2)`
- row 5: `(37*n**4 - 239*n**3 + 562*n**2 - 504*n + 336)/(32*n*(n - 2)*(n - 1))`

**`A1_std`**, basis `['x', '1x', 'x1', 'xy', 'yx']`

- row 1: `(n - 2)*(n - 1)*(47*n - 182)/(16*n)` ; `-(46*n**2 - 337*n + 698)/8` ; `-(4*n**3 - 46*n**2 + 175*n - 209)/(n - 3)` ; `2*n - 15` ; `-(14*n**3 - 123*n**2 + 477*n - 782)/(8*(n - 3))`
- row 2: `(46*n**2 - 337*n + 698)/4` ; `(64*n**3 - 619*n**2 + 1846*n - 1312)/(8*(n - 1))` ; `-(43*n**3 - 535*n**2 + 1762*n - 1312)/(8*(n - 3)*(n - 1))` ; `(14*n**3 - 123*n**2 + 477*n - 782)/(4*(n - 3))`
- row 3: `(39*n**3 - 362*n**2 + 1000*n - 656)/(4*(n - 1))` ; `(7*n**4 - 95*n**3 + 502*n**2 - 1112*n + 656)/(4*(n - 3)*(n - 1))` ; `-(43*n**3 - 535*n**2 + 1762*n - 1312)/(8*(n - 3)*(n - 1))`
- row 4: `(3*n**5 - 44*n**4 + 263*n**3 - 834*n**2 + 1352*n - 656)/(4*(n - 3)**2*(n - 1))` ; `-(8*n**5 - 101*n**4 + 384*n**3 - 201*n**2 - 1318*n + 1312)/(8*(n - 3)**2*(n - 1))`
- row 5: `(10*n**4 - 97*n**3 + 390*n**2 - 885*n + 1034)/(4*(n - 3)**2)`

**`A1_sym2`**, basis `['sym2']`

- row 1: `(n - 4)*(n - 1)*(9*n**2 - 75*n + 164)/(8*(n - 3))`

## 10. Reproduce

`m5_center.py U|L`, `m5_round.py U 0.8 0.6 OUT`, `m5_round.py L 0.6 0.5 OUT`, `m5_cert.py U|L CERT OUT`, `m5_assemble.py`, then `m5_verify_cert.py U|L symbolic|psd|numeric|brute N` (each under 3 s, independent of the rest).
