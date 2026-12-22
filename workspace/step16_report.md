# Step 16 report: audit of Channels 16 and 17, k = 2 window, W_{5,5}

Labels: **[exact]** rational arithmetic or symbolic identity; **[proof]** written proof below; **[numeric]** floating point only.
WebSearch was not used, so no priority claim is made for anything here.

## 1. Second inequality at k = 2: status by n

| n | status | evidence |
|---|---|---|
| 3..28 | holds | earlier certificates |
| **29..37** | **holds** (new) | sharp Lemma K [proof] + exact Level-3 certificates `s16_k2_cutcert_n*.json`, checked by `src/wv_verify_cutcert.py` [exact] |
| 38..49 | **open** | no counterexample found, no certificate |
| **50, 51** | **fails** | explicit rational PSD tuples (d = 50; also d = 51 at n = 51) [exact] |
| >= 52 | fails | explicit family [proof]; every n in 52..3000 also checked one by one [exact] |

## 2. Channel 16

### 2.1 Witnesses
- n = 100, d = 81: lam_max(T) = 9820 and W_phi = 9722 confirmed; excess 2.0367e-5 [exact].
- n = 52, d = 51 (m=50, N=2, x=1/7, q=1/250, p=522/5) confirmed; excess 1.22e-8 [exact].
- n = 2056, rank 1, d = 257 confirmed; excess 3.29e-6 [exact]. Here p = 2.1 is measured in units of N, i.e. p = 3780.
- Fully rational versions exist for all three (`s16_k2_rational_witnesses.json`). On R phi + R^m use v_b = e_b + gamma 1 and w = a phi +- c 1; no square roots are needed. PSD of n = 52 and 100 by LDL^T; the rank-1 matrices are positive multiples of v v^T.
- n = 50 and 51: `s16_k2_witness_n50_N1.json` (m=49, N=1, excess 4.58e-10), `..n51_N1.json` (1.87e-8), `..n51_N2.json` (3.19e-9). A second script (`src/wv_k2_check_json.py`) rebuilt every matrix densely and confirmed A >= 0, mu I - T > 0 and <W>_psi > (1-1/n) mu [exact].
- Conjecture S: the n = 3 counterexample is correct (6.192 > 5.6; e_1 is the top eigenvector of W). The k = 2 inequality itself still holds there.

### 2.2 Failure for all n >= 52 [proof]
Take N = 2, m = n-2 >= 50, w = sqrt(1-q) phi +- sqrt(q) eta, x = 1/sqrt(m), p = msx.
T_phi - n Q_phi = Nq[(1-q)(p - 2N(1-q)) - m(2-q)] [symbolic], which is positive for p = 2n(1+delta) and small q.
As q -> 0, T_phi -> n^2 and T_eta -> p^2 (x + (1-x)^2/(x(m-1))) = 2p^2/(sqrt(m)+1), which is below n^2 for small delta exactly when m > 49. T_std/T_eta -> (1-x)/((m-1)x) < 1, and the +- pair kills the phi-eta entry.

### 2.3 Lemma K: true, and improved to the sharp constant [proof]
**kappa_n = sup lam_max(P)^2/lam_max(T) = (sqrt(n)+1)/2 exactly.** Channel 16 had only the interval [(sqrt(n)+1)/2, (sqrt(n+1)+1)/2].

Proof. Let P eta = p eta, |eta| = 1, scaled so p = 1. Write A_a eta = a_a eta + xi_a with xi_a orthogonal to eta, C_a for the compression of A_a to eta-perp, y_a = a_a^2, r_a = |xi_a|^2, z_a = y_a + r_a, so sum z_a = 1. Terms with a_a = 0 have A_a eta = 0 and drop out.
1. P is block diagonal and P' = sum_b (xi_b xi_b* + C_b^2) on eta-perp, so <T>_eta = sum_a y_a + sum_a <xi_a, P' xi_a>.
2. Positivity gives <xi_a, C_a xi_a> >= r_a^2/a_a. So the b = a part of <xi_a,P'xi_a> is at least e_a := r_a^2 z_a/y_a.
3. P eta = eta gives sum_b zeta_b = 0 for zeta_b = a_b xi_b + C_b xi_b, and <xi_a,zeta_a> >= r_a z_a/a_a = sqrt(e_a z_a). By Cauchy-Schwarz twice, the b != a part is at least e_a z_a/(1-z_a).
4. So <T>_eta >= sum_a [y_a + r_a^2 z_a/(y_a(1-z_a))]. Minimising over y_a at fixed z_a gives g(z) = 2z^{3/2}/(1+sqrt z).
5. With q = sqrt z, g'(z) = q(3+2q)/(1+q)^2 is increasing, so g is convex and <T>_eta >= n g(1/n) = 2/(sqrt(n)+1).
If some z_a = 1, then all other xi_b vanish, step 3 forces xi_a = 0, and <T>_eta >= 1. Equality holds for the simplex family with m = n, x = 1/sqrt(n).

Dropping step 3 gives the weaker constant (sqrt(n+1)+1)/2 by the same method. The identity (8u^2+12u+3)^2 - 64u(1+u)^3 = 8u+9 is correct. All one-variable steps were checked in SymPy; a random search never exceeded the sharp value.

### 2.4 Theorem C: true [proof]
- Upper side: with lam_max(T) = 1, T_psi <= sqrt(kappa_n)|P psi| and Q_psi >= |P psi|^2/n, so **1 - rho_n >= 2/(n(sqrt(n)+1))**.
- Lower side: rank-1 family with m = N = r^2, x = 1/r, q = 1/3, p = Nr/18 has 1 - ratio = 54/(r^2(r+30)). T_phi - T_eta and T_phi - T_std are positive rational functions of r. So 1 - rho_n <= 108 sqrt(2) n^{-3/2} along n = 2r^2.
- For the full Theta statement at every n, pad with zero matrices: this keeps W and T, and the constant grows by a bounded factor.

### 2.5 Theorems B and L
- Theorem B [proof], in the form: A_a = I + H_a >= 0, sum H_a = 0, sum H_a^2 <= n I imply T <= nQ. Indeed nQ - T = n sum H_a^2(2+H_a)^2 - sum H_a S H_a with S = sum H_a^2, which is >= n sum H_a^2(I+H_a)(3I+H_a) >= 0.
- Theorem L: extraction confirmed numerically at n = 3, 4 (four well-conditioned level-3 points: genuine PSD matrices, same <W>, T <= 1 on V_1). At n = 29..60 I computed only the ranks of the moment blocks (trivial block rank 2 of 9), not a full extraction.

### 2.6 Window 29..49 [numeric unless marked]
| relaxation | tight | loose |
|---|---|---|
| Level 3 | n <= 28 | 29: 4.6e-6, 40: 3.5e-4, 49: 6.8e-4 |
| Level 3 + Channel 16 constant | 29..36 | 37: 1.4e-7 (borderline), 38: 5.4e-6, 40: 3.3e-5 |
| Level 3 + sharp constant | 29..37 (**exact certificates**) | 38: 5e-7 (borderline), 39: 6.6e-6, 40: 1.9e-5 |
| Level 4 (cut hardly helps) | 29, 31, 35 | 45: 1.0e-4, 49: 2.2e-4 |

Level 4 at n = 40 and 42 is undecided: two scalings disagree at the 1e-5 level.

Counterexample side: the S_m-equivariant optimiser (3x3, N = 1..4) found nothing above 1 - 1/n for any n in 29..49. In that ansatz the second-order instability changes sign between n = 49 (-1.09e-4) and n = 50 (+7.3e-5). This is evidence, not proof, that 50 is the first failure. The full optimiser also misses the tiny violations at 50..54, so its silence below 50 is weak evidence on its own.

### 2.7 Slips
1. The task text gives x = 1/m for the n >= 52 family. That fails (T_eta > T_phi at n = 52, 60, 100, 400). It must be x of order 1/sqrt(m), as in the x = 1/7 witness.
2. Lemma K is not sharp as stated; see 2.3.
3. The Channel 16 file contains only a summary, not its proofs. Lemma K and Theorem C are therefore proved here independently, not checked line by line.

## 3. Channel 17
- sum A_i = nI, W u = c_m u and the three-term recurrence agree with dense exact multiplication at (6,6), (7,7), (7,8), (8,8), (8,9), (8,10) [exact]. All claimed values are correct, including 65/64, 222973/156250 and 30926416/26796875. (972608/546875 at (8,8) reduces to 138944/78125.)
- Pure-Q symmetric PSD unital witnesses (LDL^T): (8,9) on Q^9 + Q^36 with value 1.36826, and (8,10) on Q^10 + Q^45 with value 1.11502 (`s16_m8_n9_upper_rational.json`, `s16_m8_n10_upper_rational.json`). These are my own; the channel file does not list its entries.
- Hence **n_0^+(8) >= 11** [exact]. The family peaks at 0.9515 at (8,11) [numeric].
- **General theorem [proof].** The transfer matrix minus I has characteristic polynomial x(x^2+2 beta x+kappa^2+mu^2). If kappa^2+mu^2 = 2 beta and cos(theta) = 1-beta, then c_m = 1 + kappa^2/(2 beta cos(theta/2)) * (cos((m-1/2)theta) - cos(theta/2)), which exceeds 1 for 2pi/m < theta < 2pi/(m-1). The saturated value satisfies kappa^2+mu^2-2 beta = (3-beta n)/(n-3), so the choice is allowed iff beta <= 3/n, i.e. for n < 3/(1-cos(2pi/m)).
- Exact check at every n in the range for m = 7, 8, 9, 10, 12, 20: ceilings 8, 11, 13, 16, 23, 62. **For m = 5 and 6 the range n >= m is empty** (bounds 4.34 and 6), so "m >= 5" is true but says nothing there.
- Lower side at (8,14): Zhong's family gives -0.984726 at beta = 1/17, confirmed.
- **Not checked:** the claims that L8 is unbounded, that abcd alone suffices at m = 8, the P0-P3 block counts, and the first-order claims about other representations at (8,14).

## 4. W_{5,5} <= I: settled
The L5 SDP has 81 Gram entries and 51 equalities; sup = 1.0000002 [numeric]. `m5_n5_upper_cert.json` is an exact certificate with 10-bit entries. Its verifier expands all squares over words in {1..5}: 51 classes, zero residual, all LDL^T pivots positive after removing the kernel of A_i = I/5 [exact]. So **n_0^+(5) = 5**, and the "5 or 6" entry can be replaced. The paper was not edited.

## 5. Pruned L7 at m = 6
Largest block 15 instead of 28, 327 Gram entries instead of 1008. It still gives exact certificates at (6,8) lower, (6,7) upper and both sides at n = 12, and fails at (6,7) lower and (6,6) upper, where the inequality is false. Pruned L9 (P0/P1) is worth trying for m = 8.

## 6. Files
`src/`: wv_k2_refute_verify, wv_k2_window_probe, wv_k2_second_order, wv_k2_exact_n50, wv_k2_check_json, wv_k2_cut_cert, wv_verify_cutcert, wv_k2_theorems, m8_ch17_verify, m5_n5_upper_cert, m6_pruned_l7_check. No file under `AutoMath/` was touched.
