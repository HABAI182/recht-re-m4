# Step 32: the second Recht-Re inequality for general k

Setting: `E_wo`, `E_wr` as in `WeakVarK2/Statement.lean` (words `A_{i_k}...A_{i_1}A_{i_1}...A_{i_k}`); real symmetric PSD matrices; `K = k-1`.

## Results

| k | holds (proved) | fails (proved) |
|---|---|---|
| 2 | n <= 38 (steps 16-25) | every n >= 39 (steps 23-26) |
| 3 | **3 <= n <= 77** | **every n >= 12888**, d >= 8176 |
| 4 | - | **n = 6 205 739** |
| 5 | - | **n = 4 822 582 619** |
| 6 | - | **n = 5 503 601 250 000** |
| every k >= 2 | - | **every n >= 2^(3k^2+2k+8)**, d >= 2^(3k^2+2k+1)+k |
| every k >= 7 | - | **every n with k <= n <= 2k-7**, d >= n |

- Theorem A (every k >= 2) and Theorem B (k >= 7) are hand proofs. Their constants are checked by program; Theorem A for k <= 14 only.
- Everything in bold was checked only by programs written in this session. Nothing is in Lean, there was no separate referee, and no literature search was done.

**Not determined**
- k = 3, 78 <= n <= 12887.
- The smallest failing n for k = 3, 4, 5, 6. The numbers above are the smallest found in one family, not minimal. For k = 2 the same family starts to fail near n = 77, while the true threshold is 39.
- k = 4, 5, 6: n between the witness and the bound of Theorem A. It is not known that failure at n implies failure at n+1.
- k >= 7: n between 2k-7 and the bound of Theorem A.

## 1. Theorem A: failure for every k >= 2 and all large n

**Matrices.** On `R phi + span(v_0..v_{K-1}) + R^N`:
- 2 probes `(phi +- eps v_0)(phi +- eps v_0)^T`;
- hops `phi phi^T + h_i w w^T`, `w = 2v_{i-1} +- v_i`, i = 1..K-1, m copies for each sign;
- N jumps `phi phi^T + beta (x v_{K-1}+e_r)(x v_{K-1}+e_r)^T`;
- the remaining matrices are `phi phi^T`.

Write B for the part of a matrix on `V = phi^perp`, `y = v_0`, and `Phi(X)` for the average of `B X B`.

**Step 1 (second order).** Changing the sign of V swaps the probes, so `E_wr` is block diagonal. For r letters let `s_r` be the average of `|B..B y|^2` over all index words (all n matrices, probes counted as B = 0). Let `s0_r` and `m0_r` be the averages of `|B..B y|^2` and `<y,B..B y>` over distinct non-probe matrices. Then

`<phi,(E_wo-E_wr)phi> = 2 eps^2/(n(n-1)) F + O(eps^4)`,
`F = sum_{r=0}^{K} [(n-1-r) s0_r - (n-1) s_r] - 2 sum_{r<K} (K-r) m0_r`.

If `F > 0` and `||Phi^k(I)|V|| < 1`, then for small eps `||E_wr||` is its phi-entry and the inequality fails. Zero padding gives all larger d.

**Step 2 (scalar chain).** Averaging over signs makes `Phi^j(I)` diagonal on the chain. The transfer matrix T is tridiagonal with `T(i,i) = f_i/4 + 4f_{i+1}`, `T(i-1,i) = T(i,i-1) = f_i`, where `f_i = 8 m h_i^2/n` and `f_0 = f_K = 0`.

Parameters: `f_i = 2^-(3i+2)`, `Pi = f_1...f_{K-1}`, `L = 5/2`, `s0 = L/Pi`, `eta = 1/(K 2^(3K+3))`, `x^2 = eta/s0`, `S = beta^2 N/n = s0/x^2`, `N = 2^(3k^2+2k+1)`.

**Step 3 (walk bound).** Let `z_j = T^j e_{K-1}` and `pi_j = f_{K-j}...f_{K-1}`. Then `z_j(i) = 0` for `i < K-1-j`, and `z_j(i) <= pi_j` for `j <= K-1`. Induction:
- `i = K-1-j`: only the forward term is nonzero, and equality holds;
- `i = K-j`: the backward term is 0, the rest is at most `(f_i/4+5f_{i+1}) pi_{j-1} <= (7/8) f_i pi_{j-1}`;
- larger i: at most `(5f_i/4+5f_{i+1}) pi_{j-1} <= (15/8) f_i pi_{j-1} <= pi_j`.

Row sums of T are at most `5 f_1 = 5/32`.

**Step 4 (`||Phi^k(I)|V|| < 1`).** Let `om_j = <v,Phi^j(I)v>` for `v = x v_{K-1}+e_r`, and `chi_j(i)` the diagonal entries on the chain. Then
- `chi_j = T^j 1 + s0 sum_{l<j} om_l z_{j-1-l}`, `om_0 = 1+x^2`;
- `om_l = x^2 (T chi_{l-1})(K-1) + S(x^4+(2x^2+1)/N) om_{l-1}`.

With `f* = 2^-(3K-1)` one has `S x^4 = eta = f*/(16K)` and `S(2x^2+1)/N <= f*/(16K)`. Induction gives `om_l <= f* f_1...f_{l-1}/(4K)` for `1 <= l <= K`. Inserting this,
`chi_k <= (5/32)^k + (5/32)L(1+x^2) + L f*/4`, and the norm is at most this plus `L f*/(4K)` and a negligible term. The total is below 3/4.

**Step 5 (F > 0).** From `v_0` a jump needs K-1 hops first. So in words of length <= K a jump occurs only as the last letter of the word hop 1, ..., hop K-1, jump, whose indices are automatically distinct. These words contribute at least L to `s_K`. Since `(n-1-r) n^r/(n-2)_r >= n-1 + (r(r+1)/2)(1-(r+3)/n)`,

`F >= (K(K+1)/2)(1-(K+3)/n) L - Rep - 2 sum_{r<K}(K-r)|m0_r|`.
- `Rep` (words of hops with a repeated index) is at most `(625/16)(n/2m) sum f_i^2 sum_r C(r,2)(5/32)^(r-2) <= 0.07(K-1)`, from `||B|| = 5h_i`, `||avg B^2|| <= 5/32` and `n/(2m) <= 1.01(K-1)`.
- `|m0_r| <= 1.01 (5/32)^(r/2)`, so the last sum is at most `3.33 K`.

For K = 1: `F >= 2.49 - 2 > 0`. For K >= 2: `(K+1)/2 * 2.49 > 3.33 + 0.07`. QED

`src/s32_theorem_all_k.py` checks each estimate exactly for k = 2..14 and evaluates rational members of the family end to end for k = 2..5 at `n = 2^(3k^2+2k+8)+12345`.

## 2. Theorem B: failure for k >= 7 and k <= n <= 2k-7

Family of De Sa type in dimension n: `A_j = (I + u z_j^T + z_j u^T)^(1/2)`, `z_j` a regular simplex orthogonal to u. Here `E_wr = I`. With `rho = 1/(n-1)` and `N_k = <u,E_wo u>`:

`alpha' = (alpha - rho C)/sqrt2`, `C' = C + alpha' + rho C`, `N' = N - 2 rho alpha C`, start `(1,0,1)`.

**Exact invariant.** `N_k - 1 = rho/D (q(1,0) - q(alpha_k,C_k))`, with `q = (rho+sqrt2+3)a^2 + 2(1+rho)aC + (sqrt2+1-rho)C^2` and `D = (sqrt2-1-rho)(rho+sqrt2+2) > 0`.

- 7 <= n <= 101: all 2304 pairs with `(n+7)/2 <= k <= n` checked exactly in Q(sqrt2).
- n >= 102: `C_k = (l+^k - l-^k)/(sqrt2 (l+ - l-))`, `l+ <= 1 - sqrt2 rho`, `l-/l+ <= 3/4`. Hence `alpha_k <= 0` and `|alpha_k|` is small against `C_k`, so `q <= (sqrt2+1)C_k^2 <= (sqrt2+1)/(2 disc) e^(-sqrt2) < 4.336 < sqrt2+3 <= q(1,0)`.

For this family alone, exact tables for k <= 32 show failure exactly for `n = k..n_max`: 7 (k=7), 9 (k=8), 13 (k=10), 38 (k=20), 68 (k=32), and never for k <= 6.

## 3. Witnesses for k = 3, 4, 5, 6

`workspace/s32_witness_k{3,4,5,6}.json`: Theorem A's family with free rational hop vectors `a_i v_{i-1} +- b_i v_i`. Dimensions d = 7901, 3324451, 2666293968, 3108512088410.

`src/s32_weakvar_k_verify.py` (standard library, exact):
- decides `||E_wr||` exactly and computes `<phi,E_wo phi>` exactly at a finite rational eps;
- agrees with brute-force dense matrices at (k,n) = (2,6), (3,7) twice, (4,8), (5,9);
- rejects 3 altered inputs per witness.

The excess `<phi,E_wo phi> - ||E_wr||` is tiny (6e-26 for k = 3, 1e-58 for k = 6) but exact; these cannot be seen in floating point.

**All n >= 12888 for k = 3** (`src/s32_k3_all_n.py`): F has a closed form in n, checked against word enumeration. n = 12888..13288 are checked one by one, n >= 13289 by one estimate.

## 4. k = 3 holds for 3 <= n <= 77

One exact certificate per n (`workspace/s32_k3_cert_n*.json`):
`(n)_3 - D = sum K0(u,v)u*v + sum K_A(u,v;k)u*A_k v + sum K_R(u,v)u*(n^3-R)v`, words of length <= 4, 3, 1.
`src/s32_k3_cert_verify.py` checks every word pattern of length <= 8 and positivity of all kernels. It shares no code with the generator but is adapted from the step 24 verifier. For n <= 7 positivity uses a floating Cholesky factorisation with an error bound; for n >= 8 it is exact.

No certificate was found at n = 78, 79, and the relaxation value exceeds the target from n = 80 (numerical). This limits the relaxation, not the inequality.

## 5. Small n for k = 4, 5, 6 (numerical only)

Cyclic-equivariant search with 1024-5120 starts per case at (4,4), (5,5), (6,6), (6,7) found nothing above 1. With the same time budget it found the known failure (7,7) for 3 of 3 seeds; with a quarter of the budget it missed it once. This is weak evidence, not a proof. An earlier unstructured search missed (7,7) and was discarded.

So the failures found for k = 3..6 start at rapidly growing n, while from k = 7 on a different family already fails at n = k.

## 6. Notes for later steps
- Between two uses of the same signed matrix the sign average keeps off-diagonal terms `(B_ii B_jj + B_ij^2) Z_ij`. Dropping them gives thresholds 10 to 18 percent too low for k = 4, 5. Exact evaluation exposed this.
- Maximise F under explicit eigenvalue constraints (SLSQP). The normalised ratio is not smooth at the optimum.
- A more general search (`src/s32_orbits.py`, up to three hop types, jump vectors `x v + f_r` with f_r a regular simplex) crosses F = 0 near n = 12600 for k = 3, about 2 percent below the witness (numerical). It was not turned into an exact witness, so 12888 can be lowered slightly.
- `src/s32_small_n_gpu.py`, `s32_cyclic_gpu.py`, `s32_warm.py` and `s32_explicit_opt.py` are superseded searches; the first two miss (7,7). Do not use them as evidence.
- `dead_ends.md` was not edited because this step owns only `s32_*` and `step32_*` files.
- Lean: Theorem A needs only finite sums, an induction on a tridiagonal matrix and a continuity argument in eps. Theorem B needs the 2x2 recursion and 95 exact sizes. Not started.
