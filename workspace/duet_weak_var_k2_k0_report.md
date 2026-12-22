# Duet Channel 7 (`weak-var-k2-and-k0`) — Full Report
URL: `https://claude.ai/duet/chan_01PNVEGAn4W5rdioWMcN2G88`
Completed: `2026-12-22T04:48Z`

Here is the full report. Short version: I could not fully prove the rank-1 case for general n. I did prove a new any-rank sufficient condition, which covers equal-scale projections. I also reduced general rank 1 to one scalar inequality that your GPU can test directly. The Level-3 SDP spec is complete, with block sizes checked by dimension count at n = 3, 4, 5, 6. No construction I could evaluate breaks (6,6), (5,5) or (6,7). I give the full De Sa spectrum there, plus four exact families for the GPU.

All work was by hand in this chat, with no terminal and no code. Labels: `[proved]`, `[exact]` (closed form, checked on a case), `[hand-numeric]` (8-digit hand arithmetic, needs an exact re-check), `[conjecture]`.

## Weak-variance k = 2: rank-1 / projections, Level-3 SDP blueprint, and the (k, n) frontier

### Notation
PSD $A_1, \dots, A_n$. $P = \sum A_a^2$, $Q = \sum A_a^4$, $T = \sum_b A_b P A_b$, $W = T - Q = \sum_{a \ne b} A_b A_a^2 A_b$, $c = 1 - 1/n$. The $k = 2$ conjecture is $\lambda(W) \le c \cdot \lambda(T)$, where $\lambda$ is $\lambda_{\max}$ throughout. Identity used below `[exact]`: $cT - W = Q - T/n$.

---

## STAGE 1: rank 1 and scaled projections

### 1.1 The exact rank-1 reduction `[proved]`
Write $A_a = \sigma_a v_a v_a^*$ with $|v_a| = 1$, $\sigma_a \ge 0$, and set $s_a = \sigma_a^2$, $\Pi_a = v_a v_a^*$, $N_{ab} = \langle v_a, v_b \rangle$ and $K = N \circ \bar N$ (so $K_{ab} = |N_{ab}|^2$, $K_{aa} = 1$). Then $A_b X A_b = s_b \langle v_b, X v_b \rangle \Pi_b$, and $P = \sum s_a \Pi_a$, so with $g_b := \langle v_b, P v_b \rangle = (Ks)_b$:
- $T = \sum_b \tau_b \Pi_b, \quad \tau = s \circ Ks$
- $W = \sum_b w_b \Pi_b, \quad w = s \circ (K - I)s$
- $Q = \sum_b s_b^2 \Pi_b$

With $V = [v_1 \dots v_n]$ and $D$ diagonal, $\lambda(V D V^*) = \lambda(D^{1/2} N D^{1/2})$. So the rank-1 $k = 2$ statement is exactly
$$(L1)\quad \lambda(D_w^{1/2} N D_w^{1/2}) \le c \cdot \lambda(D_\tau^{1/2} N D_\tau^{1/2}).$$
This is Lemma 1.1, with $s$ read as the squared scales. It also shows that rank-1 $k = 2$ is a statement about $n \times n$ data $(N, s)$ only, in any dimension $d$.

### 1.2 New theorem: a spectral-spread condition, any rank `[proved]`
**Theorem A.** Let $m := \min_a \lambda_{\min}^+(A_a^2)$, the smallest nonzero eigenvalue over all $A_a^2$. If $\lambda(P) \le n \cdot m$, then $T \preceq n Q$. Hence $W \preceq c T$ (the Loewner form), and in particular $\lambda(W) \le c \cdot \lambda(T)$.

**Proof.**
$P \preceq \lambda(P) I$ gives $A_b P A_b \preceq \lambda(P) A_b^2$, so $T \preceq \lambda(P) P$.
Spectrally, $A_a^4 \succeq m A_a^2$ for each $a$, so $Q \succeq m P$.
So $T \preceq (\lambda(P)/m) Q \preceq n Q$, and then $W = T - Q \preceq T - T/n = cT$. $\square$

**Corollaries `[proved]`:**
- Equal-scale projections of any rank: $A_a = r \Pi_a$ gives $m = r^2$ and $P = r^2 \sum \Pi_a \preceq n r^2$. So $k = 2$ holds, even in Loewner form.
- Rank 1: Loewner holds whenever $g_b \le n s_b$ for every $b$. That covers equal scales, and any $s$ with $\sum_a s_a \le n \min_a s_a$.
- Equality holds at the collinear uniform tuple ($\lambda(P) = n m$ exactly). So the theorem is sharp at the extremal point.

### 1.3 $n = 2$, rank 1, by testing at the top eigenvector of $W$ `[proved; agrees with Recht–Ré]`
$W = s_1 s_2 \kappa (\Pi_1 + \Pi_2)$ with $\kappa = |\nu|^2$ and $r = |\nu|$. Its top eigenvector $\psi$ of $\Pi_1 + \Pi_2$ has $p_1 = p_2 = (1+r)/2$, and $\lambda(W) = s_1 s_2 \kappa (1+r)$. Then $\lambda(T) \ge \langle T \rangle_\psi = \lambda(W) + (s_1^2 + s_2^2)(1+r)/2$. So $\lambda(W) \le \frac12 \lambda(T)$ follows from $s_1 s_2 \kappa \le (s_1^2 + s_2^2)/2$, which is AM–GM with $\kappa \le 1$. $\square$

### 1.4 General $n$, rank 1: what is missing `[honest]`
- **(a) Loewner fails at rank 1**: $A_1 = P_u$, $A_{a \ge 2} = \beta P_v$ is rank 1. So any rank-1 proof must use $\lambda_{\max}$; no Gram-type SOS for $T - nQ$ exists.
- **(b) The cleanest sufficient statement**: Let $\psi$ be the top eigenvector of $W$, $p_b = |\langle v_b, \psi \rangle|^2$ and $h_b = \sum_{a \ne b} s_a K_{ab}$. Then $\lambda(T) \ge \langle T \rangle_\psi = \lambda(W) + \langle Q \rangle_\psi$, so $(L1)$ follows from:
  **Conjecture S**: $\langle W \rangle_\psi \le (n-1) \langle Q \rangle_\psi$ at $\psi =$ top eigenvector of $W$.
  At rank 1 this reads: $\sum_b s_b h_b p_b \le (n-1) \sum_b s_b^2 p_b$.
- **(c) Correction to earlier report**: Take $n = 3$, $c^2 = 1/2$, $s = (1, 0.3, 0.3)$ `[hand-numeric]`:
  $W = 0.3\Pi_u + 0.48\Pi_v$, $Q = \Pi_u + 0.18\Pi_v$, $(n-1)Q - W = 1.7\Pi_u - 0.12\Pi_v$ (indefinite: Loewner fails), $\lambda(W) = 0.67302$, $p_u = 0.76501$, $p_v = 0.92402$, $(n-1)\langle Q \rangle_\psi = 1.8627 \ge 0.6730$ (Conjecture S holds!).
- **GPU test for Conjecture S**: Maximize $\langle W \rangle_\psi / \langle Q \rangle_\psi$ at $\psi =$ top eigenvector of $W$, at rank 1 and at general rank. If it fails, next candidate is mixture $\psi_t \propto \psi + t P^{1/2}\psi$.

### 1.5 Boundary tests of $(L1)$
| configuration | $s$ | $\lambda(W)/\lambda(T)$ | bound $c$ |
|---|---|---|---|
| collinear, any $s$ | $s$ | $1 - \|s\|^2/(\sum s)^2$ | equality iff $s$ uniform |
| collinear, $n=3$ | $(1, \varepsilon, \varepsilon)$ | $\approx 4\varepsilon$ | $2/3$ |
| collinear, $n=3$ | $(1, 1, \varepsilon)$ | $\to 1/2$ | $2/3$ |
| orthogonal | any | $0$ | |
| equiangular, $N_{ab}=\nu$, uniform | $1$ | $(n-1)\nu^2/(1+(n-1)\nu^2)$ | equality only at $\nu^2=1$ |
| Mercedes frame in $\mathbb{R}^2$ ($N_{ab}=-1/2$) | $(1,1,1)$ | $1/3$ ($W=\frac34 I$, $T=\frac94 I$) | $2/3$ |
| Mercedes | $(1, \varepsilon, \varepsilon)$ | $5\varepsilon/8 + O(\varepsilon^2)$ | $2/3$ |
| Mercedes | $(1, 1, \varepsilon)$ | $1/5 + O(\varepsilon)$ | $2/3$ |

### 1.6 Scaled projections $A_a = r_a \Pi_a$, arbitrary rank
Proved when $\lambda(P) \le n \min r_a^2$ (Theorem A). General unequal $r_a$ contains rank 1 as a special case.

---

## STAGE 2: Level-3 $S_n$-reduced moment SDP for $k = 2$ (exact spec)

### 2.1 The program
Variables: real linear functional $L$ on words in $1..n$, with $L(\emptyset) = 1$.
Maximize $L(W) = \sum_{a \ne b} L(b a a b) = n(n-1) y[abba]$.

Constraints:
| block | index | entries | max word length |
|---|---|---|---|
| $M_3$ | words of length $\le 3$ | $L(u^* v)$ | 6 |
| $A_a$ localizer, each $a$ | words of length $\le 2$ | $L(u^* a v)$ | 5 |
| $(I - T)$ localizer | words of length $\le 1$ | $L(u v) - \sum_{b,c} L(u c b b c v)$ | 6 |
| optional $(I - A_a^2)$ localizer | words of length $\le 2$ | $L(u v) - L(u a a v)$ | 6 |

Validity of optional constraint `[proved]`: $W = \sum_{a \ne b} (A_a A_b)^*(A_a A_b)$, $I - Q = (I - T) + W$, $I - A_a^4 = (I - Q) + \sum_{b \ne a} A_b^4$, $I - A_a^2 = \frac12(I - A_a^2)^2 + \frac12(I - A_a^4)$ (Archimedean!).

Dual (Lean certificate):
$$c \cdot 1 - W = \sigma_0 + \sum_a \sum_j h_{aj}^* A_a h_{aj} + \sum_r f_r^* (1 - T) f_r \quad [+\sum g^*(1 - A_a^2) g]$$
with $\deg \sigma_0 \le 6$, $\deg h \le 2$, $\deg f \le 1$.

Primal optimum candidate `[exact]`: $y^*(w) = n^{-|w|/2}$ ($A_a = n^{-1/2}$), with value $c = 1 - 1/n$. Dual Gram blocks must annihilate $y^*$ (kernel pinning).

### 2.2 Orbit variables ($S_n \times$ reversal)
Canonical representative: $\min(\mathrm{RGS}(w), \mathrm{RGS}(\mathrm{rev}(w)))$ in lex order.
Count $(B_L + F_L)/2$ (OEIS A080107):
- $L=0: 1$, $L=1: 1$, $L=2: 2$, $L=3: 4$, $L=4: 11$, $L=5: 32$, $L=6: 117$, total $= 168$ (for $n \ge 6$).
- Bug trap: moment entry is $y[\mathrm{canon}(\mathrm{rev}(u)\cdot v)]$, NOT $y[\mathrm{canon}(u\cdot v)]$.

### 2.3 Block structure `[exact; dimensions checked]`
Patterns of length $\le 3$:
- $k=0$: $\emptyset$
- $k=1$: $a, aa, aaa$
- $k=2$: $ab, aab, aba, abb$
- $k=3$: $abc$

Moment matrix $M_3$ block sizes:
| $n$ | blocks (size: irrep) | dimension check |
|---|---|---|
| $\ge 6$ | 9:(n), 14:(n-1,1), 7:(n-2,2), 7:(n-2,1,1), 1:(n-3,3), 2:(n-3,2,1), 1:(n-3,1^3) | $n=6$: $9+70+63+70+5+32+10 = 259 = 1+6+36+216$ ✓ |
| $5$ | 9:(5), 14:(4,1), 7:(3,2), 7:(3,1,1), 2:(2,2,1), 1:(2,1^3) | $9+56+35+42+10+4 = 156$ ✓ |
| $4$ | 9:(4), 14:(3,1), 6:(2,2), 7:(2,1,1), 1:(1^4) | $9+42+12+21+1 = 85$ ✓ |
| $3$ | 9:(3), 13:(2,1), 5:(1^3) | $9+26+5 = 40$ ✓ |

$A_a$ localizer: same table restricted to length 1..3 (trivial block drops from 9 to 8; all other blocks unchanged).
$(I - T)$ localizer: $2 \times 2$ on $(n)$ and $1 \times 1$ on $(n-1, 1)$.

### 2.4 Explicit basis vectors & generic recipe
Generic bug-free recipe for every $\lambda$:
- $R_\lambda =$ average over row group $S_\lambda$ (Young subgroup).
- $P_\lambda = (d_\lambda / n!) \sum_g \chi_\lambda(g) \rho(g)$.
- $Y_\lambda =$ orthonormal basis of $\mathrm{range}(P_\lambda R_\lambda)$ (assert rank equals table 2.3).
- Block $= Y_\lambda^T (\sum_o y_o E_o) Y_\lambda$.

### 2.5 Clarabel encoding and unit tests
- Verify Clarabel `PSDTriangleConeT` scaling ($\sqrt{2}$ off-diagonals, upper triangle column-wise) on a $2 \times 2$ test.
- Unit tests: (1) random feasible moments PSD to $10^{-12}$; (2) $y^*$ feasible with value $c$; (3) Level 2 reproduces bound $1$; (4) $n = 2$ at Level 3 gives $c = 1/2$.

---

## STAGE 3: the $(k, n)$ frontier

### 3.1 Full spectrum of De Sa's $E_{\mathrm{wo}}$ `[proved]`
$E_{\mathrm{wo}} = a I + b u u^T$, $\lambda(E_{\mathrm{wo}}) = \max(N_k, a_k)$.
Formula: $a_k = \frac{n-k}{n} F_0 + \frac{1}{n} \sum_{t=1}^k F_t$, with recursion state $(\alpha, C, c_1, N)$ starting at $(0, 1, 1, 1)$, $\rho = 1/(n-1)$, $\sigma = 1/\sqrt{2}$:
- unused $j \ne 1$: $\beta = -\rho C$
- $B_1$: $\beta = c_1(1+\rho) - \rho C$, $c_1 \leftarrow c_1 + \alpha' - \beta$
- always: $N \leftarrow N + 2\alpha\beta$, $\alpha' = \sigma(\alpha + \beta)$, $C \leftarrow C + \alpha' - \beta$.

Values `[hand-numeric]`:
- $(5,5)$: $N_5 = 0.70502$, $a_5 = 0.41577$, $\lambda = 0.7050$
- $(6,6)$: $N_6 = 0.89330$, $a_6 = 0.51687$, $\lambda = 0.8933$
- $(6,7)$: $N_6 = 0.79326$, $a_6 = 0.64760$, $\lambda = 0.7933$ ($F_0 = 1.33048$)

### 3.2 Complex equatorial $2 \times 2$ family is dead `[exact]`
For $(6,6)$, $c_6 = 247.5/720 = 11/32$.

### 3.3 GPU-ready exact families (F1–F4)
- **F1 (generalized unital De Sa, 2 params $(y, \gamma)$)**: On $\mathrm{span}\{u, z_j\}$, $M = \begin{pmatrix} x & \gamma \\ \gamma & y \end{pmatrix}$ with $x = 1 + (y-1)/(n-1)$, $\gamma^2 \le xy$; identity on complement. $\sum A_j = n x I$, $E_{\mathrm{wr}} = x^k I$. Ratio $= \lambda(E_{\mathrm{wo}})/x^k$. Best bet for breaking $(6,6)$ or $(6,7)$ via $y > 1, \gamma > 1$.
- **F2 (lifted simplex, non-unital, 3 params $(\gamma, \theta, n)$)**: $z_j = \cos\theta \hat z_j + \sin\theta w$, $A_j = I + \gamma(u z_j^T + z_j u^T)$ in $\mathbb{R}^{n+1}$.
- **F3 (full $S_n$-equivariant unital on $\mathbb{R}^n$, 3 params)**: $A_j = \alpha I + \beta J + \kappa e_j e_j^T + \delta(e_j 1^T + 1 e_j^T)$ with $n\beta + 2\delta = 0$.
- **F4 (Fourier-weighted complex simplex, unital)**: $z_j = \sum_{m=1}^{n-1} w_m \omega^{jm} f_m$ with $\sum w_m^2 = 1$, $A_j = I + \gamma(u z_j^* + z_j u^*)$.
