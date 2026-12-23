# Claude Duet Channel A — Recht–Ré Second Inequality (`weak-variance-conj`) Tightening
- **URL**: `https://claude.ai/duet/chan_01Ksr27TZERRCRJrA6tQgwGc`
- **Harvested**: 2026-12-23 11:53 UTC+8
- **Status**: COMPLETED (unreferenced / unrefereed — pending independent hostile referee in Channel C!)

## Executive Summary
- **Large `k`**: `weak-variance-conj` fails for **EVERY `k >= 61` and EVERY `n >= k`** (in dimension `d >= 3` once `n > (12/5)k - 22` or `n > nu(k)`, and `d >= n` in the De Sa band!).
- **Every `k >= 2`**: fails for **ALL `n, d >= 2^(31k)`** (single-exponential, dropping from `2^(3k^2+2k+8)`).
- **Theorem B'**: 2,304-pair table shrinks to **51 values of `n` (`n = 7..57`, one `k` each)**, analytic proof from `n >= 58` (and `n >= 33` for `n <= (12/5)k - 22`), exact asymptotic slope `gamma_* = 2 sqrt(2) / ln((11 + 8 sqrt(2))/7) = 2.439790311883867...`.

---

## Part 1. Statements and the reduction to F
### 1.1 Statements
Notation: `K = k-1`, `M = n-2`. "Fails at (k,n,d)" means there are real PSD `d x d` matrices with `||E_wo|| > ||E_wr||`. Padding by zeros passes a failure to every larger `d`.

**Theorem A1 (two-sign family, `d >= 3`).** The inequality fails in dimension 3 in these ranges:
- `k >= 95`: all `n > (12/5)k - 22`
- `61 <= k <= 94`: all `n > nu(k)`, where `nu(k)` is the last `n >= k` reached by De Sa (`139` at `k=61`, `161` at `70`, `186` at `80`, `220` at `94`)
- `k = 60, 59, 58, 57, 56`: `n >= 144, 148, 153, 160, 170`
- `k = 55, 54, 53, 52, 51`: `n >= 182, 200, 228, 280, 400`

**Theorem A2 (hop chain, `2 <= k <= 50`).** It fails for all `n, d >= 2^(31k)`.

**Theorem B' (De Sa family, `d >= n`).** It fails for `k >= 7, k <= n <= 2k - 7`, and for `n >= 33, k <= n <= (12/5)k - 22`.

**Corollary.**
- For every `k >= 61` and every `n >= k`, the inequality fails (`d >= n` suffices, and `d >= 3` once A1 applies).
- For every `k >= 2`, it fails for all `n, d >= 2^(31k)`.

### 1.2 Reduction
Let `V ⟂ phi` and let `B_1..B_M` be PSD on `V`. Take `eps > 0`, unit vector `v0 in V`, and:
- 2 probes `(phi +- eps v0)(phi +- eps v0)^T`,
- `M` matrices `phi phi^T + B_a`.
Put `Phi_V(X) = (1/n) sum_a B_a X B_a` on `V`, `s_r = <v0, Phi_V^r(I) v0>`, `s0_r = E ||B_{a_r}...B_{a_1} v0||^2` (distinct words), `m0_r = E <v0, B_{a_r}...B_{a_1} v0>` (distinct words).

**Lemma 1.** If `||Phi_V^k(I)|| < 1` and `F > 0`, where
`F = sum_{r=1}^K [(n-1-r) s0_r - (n-1) s_r] - 2 sum_{r=0}^{K-1} (K-r) m0_r`,
then the inequality fails for all small `eps > 0`.

---

## Part 2. Proof of Theorem A1
### 2.1 The family
`V = span(v0, v1)`, `x = 3/8`, `y = x^2 = 9/64`, `B_sigma = h (x v0 + sigma v1)(x v0 + sigma v1)^T`, `sigma = +-1`, with `ceil(M/2)` plus signs and `floor(M/2)` minus signs (4 distinct `3 x 3` matrices in all).
Constants:
- `kappa = 2y / (1 + y^2)`, `c = kappa / (1 - kappa) = 2y / (1 - y)^2 = 1152/3025`
- `delta = 0` (`M` even) or `1/M` (`M` odd)
- `M' = M - 1` (`M` even) or `M` (`M` odd)
- `G = h^2 (1 + y^2) M / n`

### 2.2 Words are sign chains
`<w_sigma, w_tau> = y + sigma*tau` and `(y + sigma*tau)^2 = (1 + y^2)(1 + kappa*sigma*tau)`. With `e_r = [y(1+y)/(1+y^2)] G^r`:
- `s_r = e_r * E_iid prod_{i<r} (1 + kappa sigma_i sigma_{i+1})` (iid signs with mean `delta`)
- `s0_r = (n/M)^r e_r * E_wo prod_{i<r} (1 + kappa sigma_i sigma_{i+1})`
- `m0_r = h^r y * E_wo prod_{i<r} (y + sigma_i sigma_{i+1})`

### 2.3 Sign-urn lemma
For `2j` distinct draws without replacement, `E prod sigma = (-1)^j q_j` with `q_j = C(floor(M/2), j) / C(M, 2j)`, `q_1 = 1/M'`, `q_{j+1}/q_j = (2j+1)/(M'-2j)`.
Expand `prod(alpha + beta sigma_i sigma_{i+1})` over subsets `S` of the `r-1` edges. If `S` has `j` runs, its sign product is a product of `2j` distinct signs, so `E_wo prod(alpha + beta sigma_i sigma_{i+1}) = sum_j (-1)^j q_j N_j`, `N_j = sum_{S with j runs} alpha^{r-1-|S|} beta^{|S|}`.

**Lemma 2.** If `r <= M/2 + 1` and `M >= 8`, then:
- (a) `E_wo prod(1 + kappa sigma sigma') >= 1 - (r-1) c / M'`
- (b) `E_wo prod(y + sigma sigma') <= y^{r-1}`
- (c) `E_iid prod(1 + kappa sigma sigma') <= (1 + c delta^2)^{r-1}`

### 2.4 Norm condition
Track `u = y Y_00 + Y_11` and `rho = Y_01 / u` under `Phi_V`. One step gives `rho' <= (x delta + 2 y rho)/(1 + y^2)`, so `rho <= x delta / (1 - y)^2` always. Therefore
`||Phi_V^k(I)|| <= G^k * (1+y)/(1+y^2) * (1 + c delta^2)^k * (1 + y (1+c)^2 delta^2 / (1-y))`.
`ln[(1+y)/(1+y^2)] = 0.1120...`, so `G = 1 - 1/(8k)` makes this `< 1` for `k >= 61, n >= 2k`. Also `h < 1` once `n >= 104`, so `m0_r <= y^r`.

### 2.5 Gain
Let `A_r = (n-1-r)(n/M)^r = (M+1-r)(1 + 2/M)^r`.
**Lemma 3.** For `0 <= r <= M/2`: `M + 1 + r - (4/3) r^3 / M^2 <= A_r <= M + 1 + r`.
Combined with Lemma 2:
`F >= sum_{r=1}^K e_r beta_r - (128/55) K`, where `beta_r = r - (4/3)r^3/M^2 - c(r-1)(1 + (r+3)/(M-1))`.

### 2.6 Conclusion
- `k >= 95, n > (12/5)k - 22`: `e_r >= a := (7/8) y(1+y)/(1+y^2) = 0.13762...`; worst case `k = 95, n = 206` gives `2.3399 - 2.3273 > 0`.
- `51 <= k <= 94`: tail value at explicit `N(k)` + finite checks (`791` pairs for `61..96`, `~2,560` pairs for `51..60`).

---

## Part 3. Uniform hops obstruction & Tuned chain (`2 <= k <= 50`)
### 3.1 Exact obstruction to uniform hop weights
Proposition: For uniform `f_i = f` and fixed `alpha, beta` (`L = K-1 >= 2`), `T_{L-1,L-1} >= 2f` gives `(T^K)_{L-1,L} >= 2^{K-1} f^K`, forcing `f <= 2^{1-K}/J`, so `Pi <= 2^{-(K-1)^2} J^{-(K-1)}` (`2^{Theta(k^2)}` blowup is unavoidable for uniform hop weights!).

### 3.2 Tuned chain (`2 <= k <= 50`)
- Hops `h_i (v_{i-1} +- (3/4) v_i)(...)^T`, `i = 1..L`, `m = floor(n/(8L))`, `2 m h_i^2 / n = g_i = 1/(64 i^2)`, `f_i = 9/(1024 i^2)`.
- `N` jumps `beta (x v_L + e_r)(...)^T`, `eta = 2 beta^2 / n = 2^-20`, `P = N beta^2 x^2 / n = J/Pi`, `4 P^2 / (N eta) <= zeta = 2^-20`.
- `H = (4L+1)(1+b^2)^4 sum g_i^2` (`b = 3/4`), `J >= 3 + (2/3)(K-1) H`.
- `n_0(k) = max(8 P^2 * 2^40 + 2, 8L(4L+1), k^2)`. For all `k = 2..50`: `ceil(log2 n_0(k)) <= 31 k` (max `1518` at `k = 50` vs `7608` previously).

---

## Part 4. Theorem B' (De Sa family)
- Monotonicity: if `alpha_k <= 0 <= C_k`, `N_{k+1} >= N_k` and sign pattern persists (`n >= 23`: `t = -alpha/C <= 1/5` invariant; `7 <= n <= 22` checked directly). Hence ONLY ONE `k = ceil((n+7)/2)` per `n` is needed!
- Analytic proof (`L = sigma alpha + C`, `sigma = sqrt(2)+1`, `r = 1 - sqrt(2) rho`):
  - `L_k <= sigma r^k / (1 - 2 sigma rho)`
  - For `n >= 33`: `-alpha_k <= 3 rho C_k`, `C_k <= sigma r^k / ((1 - 2 sigma rho)(1 - 3 sigma rho))`
  - Convexity of `Psi(rho) = ln(sigma^3/(3+sqrt(2))) - 2 sqrt(2) rho k - 2 ln(1-2 sigma rho) - 2 ln(1-3 sigma rho)` gives:
    - `k >= (n+7)/2`, `n >= 58` (51 finite rows `n = 7..57`!)
    - `k >= (5/12)(n+22)`, `n >= 33`
- Exact asymptotic slope: `gamma_* = 2 sqrt(2) / ln((11 + 8 sqrt(2))/7) = 2.439790311883867...`.
