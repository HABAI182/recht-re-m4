# Step 34: hostile referee of step 32 (general k)

`K = k-1` and `(a)_r = a(a-1)...(a-r+1)` throughout. The audit scripts use only the standard library and import nothing from `src/s32_*`.

## Verdicts

| claim of step 32 | verdict | what was wrong or missing |
|---|---|---|
| Theorem A: every k >= 2, n >= 2^(3k^2+2k+8), d >= 2^(3k^2+2k+1)+k | **PASS_WITH_REPAIR** | one estimate does not follow as written once K >= 210; two estimates stated without proof |
| Theorem B: every k >= 7, k <= n <= 2k-7, d >= n | **PASS** | two steps asserted without argument; supplied below |
| k = 3 fails for every n >= 12888, d >= 8176 | **PASS_WITH_REPAIR** | the matrix count for n >= 13289 was not justified |
| exact witnesses k = 3, 4, 5, 6 | **PASS** | - |
| k = 3 holds for 3 <= n <= 77 | **PASS** | n = 3..7 rested on floating point; now exact |

No claimed statement or constant had to change. All 75 certificates were checked, not only a sample.

**Outside this audit:** the numerical parts of step 32 (section 5, "no certificate at n = 78, 79", the relaxation from n = 80, the remarks in section 6), minimality of any threshold, and the literature. Nothing here is in Lean.

## Findings

**F1 (Theorem A, step 5): the bound 3.33 K.** The report uses `|m0_r| <= 1.01 (5/32)^(r/2)` for all r and concludes `2 sum_{r<K}(K-r)|m0_r| <= 3.33 K`. That estimate only gives a coefficient tending to 3.3404, and the conclusion fails for K >= 210 (excess 0.0036 at K = 210). The step 32 program stops at k = 14 and uses `m0_0 = 1`, so it could not show this.
*Repair:* `m0_0 = <y,y> = 1` exactly. The factor 1.01 is then needed only for r >= 1, and the coefficient is 3.3205 <= 3.33 for every K.

**F2 (Theorem A, step 4): two unproved estimates.** `S(2x^2+1)/N <= f*/(16K)` and the induction for `om_l` are stated without proof. Both are true; proofs are in section 1, (c) and (d).

**F3 (Theorem A, step 5): the weight inequality is true, and more holds.** The correction factor `1-(r+3)/n` is not needed: `(n-1-r) n^r/(n-2)_r >= n-1+r(r+1)/2`.

**F4 (k = 3, n >= 13289): matrix count.** The proof fixes N = 8173 jumps and m = floor(pn/2), and needs `2+2m+N <= n` for all n >= 13289. The quantity `n-2 floor(pn/2)` is not monotone in n (it drops after n = 13294, for example), and neither the report nor the program addresses this.
*Repair:* `p*13289/2 = 2557` is an integer and p < 1, so `n-2 floor(pn/2) >= n(1-p) >= 13289(1-p) = N+2`.

**F5 (Theorem B, n >= 102): two omitted arguments.** (i) The characteristic polynomial being positive at `1-sqrt2 rho` does not by itself give `l+ <= 1-sqrt2 rho`; the point could lie below `l-`. (ii) "`alpha_k <= 0` and small" needs an argument. Both are supplied in section 2.

**Suspected traps that turned out to be sound**
- *Normalisation.* The ratio of `1/(n)_k` to `1/n^k` enters only through the position of the last probe, which gives exactly the weights `(n-1-r)` and `(n-1)`.
- *Probes in `s_r` but not in `s0_r`.* With `sigma_inj`, `sigma_rep` the sums over injective and repeating words, `s0_r = sigma_inj/(n-2)_r` and `s_r = (sigma_inj+sigma_rep)/n^r`. The weights account for the probes, and `Rep` is the only negative contribution.
- *Sign averages.* `Phi(X)` averages over one letter at a time, so averaging over the signs is exact for `E_wr`. The off-diagonal problem of Note 6 concerns words without replacement. Theorem A never uses a diagonal form there: it bounds `sigma_inj` from below by one class of words.
- *Cross terms `v_{K-1}` - `e_r`.* They are present in `Phi^j(I)` and are contained in `M0 = (1/N) sum_r (x v_{K-1}+e_r)(x v_{K-1}+e_r)^T`, whose norm is `x^2+1/N`. They do not feed back into the chain block.
- *K = 1.* There are no hops, T = 0, and F >= 5/2 - 2 = 1/2.

## 1. Theorem A: complete repaired proof

**Matrices.** On `R phi + V`, `V = span(v_0..v_{K-1}) + R^N`:
- two probes `(phi +- eps v_0)(phi +- eps v_0)^T`;
- for i = 1..K-1 and each sign, m matrices `phi phi^T + h_i w w^T` with `w = 2v_{i-1} +- v_i`;
- N jumps `phi phi^T + beta v_r v_r^T` with `v_r = x v_{K-1}+e_r`;
- all other matrices equal `phi phi^T`.

**Parameters.**
- `f_i = 8 m h_i^2/n = 2^-(3i+2)` for 1 <= i <= K-1, and `f_0 = f_K = 0`; `Pi = f_1...f_{K-1}`.
- `L = 5/2`, `s0 = L/Pi`, `f* = 2^-(3K-1)` (equal to `f_{K-1}` if K >= 2), `eta = f*/(16K)`, `x^2 = eta/s0`.
- `S = beta^2 N/n = s0/x^2`, `N = 2^(3k^2+2k+1)`, `m = floor((n-2-N)/(2(K-1)))` for K >= 2.

**(a) Counts.** `n >= 128N` and `N >= 2^17`.
- By definition of m, `2+2m(K-1)+N <= n`. Also `2m(K-1) > n-2-N-2(K-1) >= (100/101) n`: at n = 128N this says `(27/101) N >= 2K`, and the difference of the two sides increases with n. So m >= 1 and `n/(2m) <= 1.01(K-1)`.
- `n^r/(n-2)_r <= 1/(1-K(K+1)/n) <= 1.01^2` for r <= K.

**(b) Second order.** Replacing V by -V swaps the probes, so `E_wr` is block diagonal. Let y = v_0 and let B be the V-part of a matrix, with B = 0 for the probes in what follows.
- A non-probe fixes phi. A word whose last probe (in the order of application to phi) is followed by r letters contributes `1+eps^2 |B..B y|^2` plus the probe-probe terms.
- With replacement, the last probe has r letters after it with weight `(2/n)((n-2)/n)^r`, so the coefficient is `(2/n) sum_r s_r`. The probe-probe terms cancel over the four sign pairs.
- Without replacement the weight is `(2/n)(n-1-r)/(n-1)`. Two probes with r letters between them have opposite signs and contribute `-2 eps^2 <y,B..B y>`. There are K-r such position pairs, each with probability `2/(n(n-1))`.

Hence `<phi,(E_wo-E_wr)phi> = 2 eps^2/(n(n-1)) F + O(eps^4)`,
`F = sum_{r=0}^K [(n-1-r)s0_r-(n-1)s_r] - 2 sum_{r<K}(K-r)m0_r`.
At eps = 0 the matrix `E_wr` is `1 + Phi^k(I)|V`. If `||Phi^k(I)|V|| < 1` and F > 0, then by continuity, for small eps > 0, `||E_wr||` equals its phi entry, which is smaller than `<phi,E_wo phi> <= ||E_wo||`. Adding zero rows and columns gives every larger d.

**(c) Walk bound.** `Phi` acts on diagonal chain matrices by the symmetric tridiagonal T with `T(i,i) = f_i/4+4f_{i+1}`, `T(i-1,i) = f_i`. Its row sums are at most `5f_1 = 5/32`. For `z_j = T^j e_{K-1}` and `pi_j = f_{K-j}...f_{K-1}` with j <= K-1: `z_j(i) = 0` for i < K-1-j, and `z_j(i) <= pi_j`. Induction, using `f_{i+1} <= f_i/8`:
- i = K-1-j: `z_j(i) = f_{K-j} pi_{j-1} = pi_j`.
- i = K-j: the term from i-1 is 0, the rest is at most `(f_i/4+5f_{i+1}) pi_{j-1} <= (7/8) f_i pi_{j-1} < pi_j`.
- i > K-j: at most `(15/8) f_i pi_{j-1} <= (15/64) f_{K-j} pi_{j-1} < pi_j`.

*Size of N.* `Pi^-2 = 2^(3K^2+K-4)`, hence `(16K/f*) S/N = 100 K^2/2^(K+8)`. Also `x^2 <= 1/160`. Then `100K^2(1+2x^2) <= 2^(K+8)`: check K = 1, 2, 3, and for K >= 3 the ratio of consecutive left sides is `((K+1)/K)^2 <= 16/9 < 2`. So `S(2x^2+1)/N <= f*/(16K)`. By definition `S x^4 = eta = f*/(16K)`. Hence `kappa := S(x^4+(2x^2+1)/N) <= f*/(8K)`.

**(d) Jump weights.** Let `om_j = <v_r,Phi^j(I)v_r>`. Then `Phi^j(I)|V = diag(t_j) + S om_{j-1} M0`, `t_j = T chi_{j-1}`, `chi_j = t_j + S om_{j-1} x^2 e_{K-1}`, `om_0 = 1+x^2`, `om_l = x^2 t_l(K-1)+kappa om_{l-1}`, and `chi_j = T^j 1 + s0 sum_{l<j} om_l z_{j-1-l}`.

*Claim:* `om_l <= b_l := f* f_1...f_{l-1}/(4K)` for 1 <= l <= K. Note `x^2 = (f*/(4K)) Pi/10`.
- l = 1: `om_1 <= (5/32)x^2 + kappa(1+x^2)`, at most 0.52 b_1.
- l >= 2:
  - `kappa om_{l-1} <= b_l/2`, because `f*/(8K) <= f_{l-1}/2`.
  - `x^2 (T^l 1)(K-1) <= (1/64) b_l`.
  - The term with om_0 is `eta(1+x^2) z_{l-1}(K-1) <= ((1+x^2)/4) b_l`, because `pi_{l-1} <= f_1...f_{l-1}`.
  - The terms j = 1..l-2 are `eta om_j z_{l-1-j}(K-1) <= b_l/(16K)` each, because `f* <= f_{l-1}` and the last l-1-j factors are at most `f_j...f_{l-2}`. Their sum is at most `b_l/16`.
  - The total is at most 0.84 b_l.

**(e) Norm.** In `t_k = T^k 1 + s0 sum_{l<K} om_l z_{K-l}` the l = 0 term is at most `(5/32)L(1+x^2)`, and each l >= 1 is at most `L f*/(4K)`, because `s0 b_l pi_{K-l} = L f*/(4K)`. The jump part has norm `S om_K (x^2+1/N) <= L f*/(4K) + f*^2/(64K^2)`. So `||Phi^k(I)|V|| <= 0.44` for K >= 2, and `<= 0.38` for K = 1, where T = 0.

**(f) F > 0.** For r >= 1, `(n-1-r)n^r/(n-2)_r = n prod_{i=2}^r n/(n-i) >= n(1+sum_{i=2}^r i/n) = n-1+r(r+1)/2`, and there is equality at r = 0. Therefore
`F >= sum_r (r(r+1)/2) sigma_inj,r/n^r - Rep - 2 sum_{r<K}(K-r)m0_r`, `Rep = (n-1) sum_r sigma_rep,r/n^r`.
- *Gain.* A jump acts nontrivially only on `v_{K-1}` and the e_r. From v_0 this needs K-1 hops of types 1..K-1 in order. So a jump occurs in a word of length <= K only as the last letter of hop 1, ..., hop K-1, jump, and those indices are distinct. These words give `Pi S x^2(1+x^2) >= L` in `sigma_inj,K/n^K`. The gain is at least `K(K+1)L/2`.
- *Rep.* Only words of hops have repeated indices. Fix positions p < q with the same index a. The other letters contribute at most `||avg B^2|| <= 5/32` each, and the pair contributes at most `(1/n) avg_a ||B_a||^4`, with `||B_a|| = 5h_i`. Hence `Rep <= (625/16)(n/(2m)) sum f_i^2 sum_{r>=2} C(r,2)(5/32)^(r-2)`. This is at most `(625/16)(1.01)(K-1)(1/1008)(32/27)^3 < 0.07(K-1)`.
- *m0.* `m0_0 = 1`. For 1 <= r < K only hops occur, and `|m0_r| <= sqrt(s0_r) <= 1.01 (5/32)^(r/2)`. So `2 sum_{r<K}(K-r)|m0_r| <= 2K(1+1.01*0.6537) < 3.33 K`.

K = 1: `F >= 5/2-2 > 0`. K >= 2: `F/K >= (3/2)(5/2)-3.33-0.07 = 0.35 > 0`. QED

## 2. Theorem B: complete proof

`rho = 1/(n-1)`, `s = 1/sqrt2`. In dimension n take a unit vector u and unit vectors `z_1..z_n` orthogonal to u with `<z_i,z_j> = -rho` and sum 0.

**Matrices.** `I+u z_j^T+z_j u^T` has eigenvalues 0, 2 on span(u,z_j) and 1 elsewhere. Its positive square root is `A_j = (I-uu^T-z_j z_j^T) + s(u+z_j)(u+z_j)^T`. The average of `A_j^2` is I, so `E_wr = I`.

**Recurrence.** After distinct letters the state is `a u + sum c_i z_i`. With `C = sum c_i`, its inner product with an unused z_j is `-rho C`. This gives `alpha' = s(alpha-rho C)`, `C' = C+alpha'+rho C`, `N' = N-2 rho alpha C`, start (1,0,1). All words give the same value, so `N_k = <u,E_wo u>`.

**Invariant.** With `q(a,C) = (rho+sqrt2+3)a^2+2(1+rho)aC+(sqrt2+1-rho)C^2` and `D = (sqrt2-1-rho)(rho+sqrt2+2)`, one has `-2 rho alpha C = (rho/D)(q(alpha,C)-q(alpha',C'))` as polynomials. So `N_k-1 = (rho/D)(q(1,0)-q(alpha_k,C_k))`, with D > 0 for n >= 4.

**7 <= n <= 101.** All 2304 pairs were checked exactly in Q(sqrt2). The smallest excess is 0.00625, at (k,n) = (8,9).

**n >= 102** (rho <= 1/101, 2k >= n+7). The recursion matrix has trace `tr = 1+s+(1-s)rho`, determinant `s(1+rho)` and discriminant `disc = (3/2-sqrt2)+(1-2sqrt2)rho+(3/2-sqrt2)rho^2 >= 0.0676`.
1. The characteristic polynomial at `1-sqrt2 rho` equals `(1+sqrt2)rho^2 > 0`. Also `1-sqrt2 rho > tr/2`, so the point lies to the right of both roots, and `l+ <= 1-sqrt2 rho`. Numerically `l+ >= 0.983`, `l- <= 0.7261`, `l-/l+ < 3/4`.
2. `C_k = s(l+^k-l-^k)/(l+-l-) > 0`, and `alpha_k = C_k-(1+rho)C_{k-1} = (s/(l+-l-)) [l-^(k-1)(1+rho-l-) - l+^(k-1)(1+rho-l+)]`.
3. Sign: `1+rho-l+ >= (1+sqrt2)rho`, while `(l-/l+)^(k-1)(1+rho-l-) <= (3/4)^((n+5)/2)(1+rho) <= (1+sqrt2)rho`. The last inequality holds at n = 102. From n to n+1 the square of the left side is multiplied by at most 3/4 and the square of the right side by `((n-1)/n)^2 >= (101/102)^2 > 3/4`. So `alpha_k <= 0`.
4. Size: `|alpha_k| <= C_k (1+rho-l+)/(l+(1-(3/4)^54)) <= 0.027 C_k`. Thus `(rho+sqrt2+3)|alpha_k| <= 0.12 C_k < 2(1+rho)C_k`, and `q(alpha_k,C_k) <= (sqrt2+1)C_k^2`.
5. `C_k^2 <= l+^(2k)/(2 disc) <= exp(-2 sqrt2 rho k)/(2 disc) <= exp(-sqrt2)/(2 disc)`, because `2k rho >= (n+7)/(n-1) > 1`. So `q(alpha_k,C_k) <= 4.336 < 4.414 < sqrt2+3+rho = q(1,0)`, and `N_k > 1`. QED

## 3. k = 3 and the witnesses

- **Witnesses.** A separate evaluator draws letters one at a time, probes included, and handles `E_wr` with no sign symmetry assumed. It agrees with dense matrices in all entries at (k,n) = (2,6), (3,7), (3,8), (4,8), (5,9). For all four files `||E_wr||` is the phi entry, and the excess is 5.9e-26, 3.8e-37, 1.3e-49, 1.1e-58, exactly positive. The same evaluator confirms rational members of Theorem A's family for k = 2..6 at `n = 2^(3k^2+2k+8)+777`.
- **k = 3, n >= 12888.** The closed form of F was derived again and agrees with enumeration. n = 12888..13288 pass one by one, with minimum F = 3.6e-4. n >= 13289 passes with F >= 0.029 after repair F4. The largest N is 8173, so d >= 8176.
- **k = 3, 3 <= n <= 77.** All 75 files satisfy the word identity exactly.
  - *Positivity* was proved by a different method from step 32. An S_N-invariant form on words of length <= D is >= 0 iff it is >= 0 on the vectors fixed by S_{N-j}, j = min(D,N), since every irreducible constituent has such a vector. That space splits into one block per partition of j, of size at most 163, for every n including 3..7.
  - *Each block* G is shown positive definite by an exact integer congruence `W G W^T` that is strictly diagonally dominant.
  - *n = 3..7.* Exact arithmetic works, so the floating Cholesky step is no longer needed. At n = 3 and 4 the full matrices over all words were also certified without symmetry, n = 3 by exact LDL^T as well.
  - *Substitution* of random integer PSD 2x2 matrices gives exact equality of both sides at n = 3, 5, 7 (all matrices different) and at n = 77 (two different matrices and 75 equal ones).

## 4. Notes for Lean
- Theorem A: use section 1 (f) without the factor `1-(r+3)/n`. The limit eps -> 0 needs only continuity and the sign of one polynomial coefficient.
- Theorem B: the invariant is one polynomial identity. The finite part is 2304 signs in Q(sqrt2), 95 values of n.
- For k = 3 and n >= 13289, state `2+2 floor(pn/2)+N <= n` as a separate lemma (F4).

## 5. Files
- `src/s34_referee_thmA.py`: second-order formula against dense enumeration at (2,8), (3,10), (4,10) and for unstructured random PSD matrices; all estimates exact for k = 2..20; the constants valid for all k.
- `src/s34_referee_thmB.py`: dense matrices at (3,4), (4,5), (7,7), (8,8), (8,9); the invariant; 2304 pairs; n >= 102.
- `src/s34_referee_k3_and_witnesses.py`: everything in section 3.
- Logs: `workspace/s34_thmA.log`, `s34_thmB.log`, `s34_k3_and_witnesses.log`, `s34_certs_all75.log`. All runs ended with ALL PASS.
