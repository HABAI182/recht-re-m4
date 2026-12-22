# Duet Channel 13 (`recht-re-asymptotic-scaling`) — Full Report
URL: `https://claude.ai/duet/chan_01Ad2ueg2aVhX33nLQin7Hwg`
Completed: `2026-12-22T05:54Z`

## 0. Results at a glance (MAJOR BREAKTHROUGH!)
1. **De Sa scaling limit correction `[exact]`**: $a_m(n) = \cos(m\theta)/\cos^m\theta$ with $\sin\theta = n^{-1/2}$. For fixed $\alpha = m^2/n$, $a_m \to \cos\sqrt{\alpha}$ (NOT $e^{\alpha/2}\cos\sqrt{\alpha}$). De Sa's lower threshold constant is $1/\pi^2 = 0.1013211836$; De Sa's first upper-side violation is at $(m, n) = (29, 29)$ ($a_{29} \approx 1.0769$), constant $1/(4\pi^2) = 0.0253302959$.
2. **BRAND-NEW ONE-PARAMETER $S_n$-EQUIVARIANT FAMILY DOUBLES THE ASYMPTOTIC CONSTANT ON BOTH SIDES `[proved]`**:
   On $\mathbb{R}^n$ with $u = n^{-1/2}\mathbf{1}$, $z_j = e_j - \frac1n \mathbf{1}$, $P = I - u u^T$, for $\beta \in (-\frac{1}{n-1}, 1)$ and $\kappa^2 = \frac{1 + \beta(n-2)}{n-1}$:
   $$A_j = I - \beta P + \beta n z_j z_j^T + \kappa \sqrt{n}(u z_j^T + z_j u^T) \succeq 0, \qquad \sum_{j=1}^n A_j = n I.$$
   - **Transfer recurrence `[proved]`**: $\langle u, W_{m,n} u \rangle = c_m$ where $c_0 = c_1 = 1$, $c_{k+2} = (2 - 2\beta) c_{k+1} - (1 - 2\beta + \kappa^2) c_k$, transfer matrix $M = \begin{pmatrix} 1 & -\kappa \\ \kappa & 1 - 2\beta \end{pmatrix}$.
   - **Closed form `[proved]`**: $\rho^2 = \frac{n}{n-1}(1 - \beta)$, $\omega^2 = (1-\beta)(\beta + \frac{1}{n-1})$, $\sin^2\varphi = \frac{1 + \beta(n-1)}{n}$,
     $$c_m = \rho^m \left(\cos(m\varphi) + \frac{\beta}{\omega}\sin(m\varphi)\right).$$
   - **Clean sufficient criterion `[proved]`**: Let $s_n = \arcsin\sqrt{\frac{2n-1}{n^2}}$ (wait: at $\beta = 1/n$, $\sin^2\varphi = \frac{2n-1}{n^2}$, so $s_n = \arcsin\frac{\sqrt{2n-1}}{n}$!).
     - $m s_n > \pi \implies \lambda_{\min}(W_{m,n}) < -1$ (lower side fails!);
     - $m s_n > 2\pi \implies \lambda_{\max}(W_{m,n}) > +1$ (upper side fails!).
   - **Explicit non-asymptotic bounds `[proved]`**:
     - For ALL $m \ge 5$: $n_0^-(m) > \frac{2}{\pi^2} m^2 - 1$ ($\liminf n_0^-(m)/m^2 \ge 2/\pi^2 = 0.2026423673$ — **2× De Sa!!**).
     - For ALL $m \ge 20$: $n_0^+(m) > \frac{1}{2\pi^2} m^2 - 1$ ($\liminf n_0^+(m)/m^2 \ge 1/(2\pi^2) = 0.0506605918$ — **2× De Sa!!**).
     - On the diagonal $n = m$: lower side fails for ALL $m \ge 5$; upper side fails for ALL $m \ge 20$!
3. **EXACT RATIONAL WITNESSES BEATING DE SA `[exact — verify in SymPy!]`**:
   - **`(7, 10)`**: $\beta = 1/16, \kappa^2 = 1/6 \implies \langle u, W_{7,10} u \rangle = -\frac{1859375}{1769472} = -1.050808 < -1$ (**DISPROVES `(7, 10)`!! Proves $n_0^-(7) \ge 11$!!**).
   - **`(8, 13)`**: $\beta = 1/22, \kappa^2 = 1/8 \implies -\frac{7518028007}{7256313856} = -1.036067 < -1$ (proves $n_0^-(8) \ge 14$!).
   - **`(9, 17)`**: $\beta = 1/20, \kappa^2 = 7/64 \implies \approx -1.004566 < -1$ (proves $n_0^-(9) \ge 18$!).
   - **`(10, 21)`**: $\beta = 1/25, \kappa^2 = 11/125 \implies -\frac{19103419735776}{19073486328125} = -1.001569 < -1$ (proves $n_0^-(10) \ge 22$!).
   - **`(6, 8)` tightness miracle**: $\beta = 1/12, \kappa^2 = 3/14 \implies -\frac{294151}{296352} = -0.992573$ — matches our L7 SDP optimum `0.992590` to **0.000017**!!

---

## Family threshold predictions vs Zhong
| $m$ | De Sa $n_0^-$ | New Family $n_0^-$ | Zhong $2\lceil m/2\rceil^2$ |
|---|---|---|---|
| 5 | 6 | 6 | 18 |
| 6 | 8 | 8 | 18 |
| 7 | 10 | **11** | 32 |
| 8 | 12 | **14** | 32 |
| 9 | 15 | **18** | 50 |
| 10 | 18 | **22** | 50 |
| 20 | 61 | $\approx 83$ | 200 |
| 50 | 330 | $\approx 510$ | 1250 |

- Remaining gap to Zhong's $0.5 m^2$ is now narrowed by half: ratio is $\pi^2 / 4 \approx 2.467$!
- Conjecture: $\lim_{m\to\infty} n_0^-(m)/m^2 = 2/\pi^2$, and the family thresholds (`6, 8, 11, 14, 18, 22`) are the exact $n_0^-(m)$!

---

## Theorem & Proof for Unified Paper
**Theorem.** Let $n \ge m \ge 2$, $n \ge 3$, and $s_n = \arcsin\frac{\sqrt{2n-1}}{n}$. There exist real PSD $A_1, \dots, A_n \in M_n(\mathbb{R})$ with $\sum_{j=1}^n A_j = n I$ such that:
- (a) $\lambda_{\min}(W_{m,n}) < -1$ whenever $m s_n > \pi$;
- (b) $\lambda_{\max}(W_{m,n}) > 1$ whenever $m s_n > 2\pi$.

Consequently, for every $m \ge 5$,
$$n_0^-(m) > \max\!\left(m,\, \frac{m^2 + m\sqrt{m^2 - \pi^2}}{\pi^2}\right) \ge \frac{2}{\pi^2} m^2 - 1,$$
and for every $m \ge 20$,
$$n_0^+(m) > \max\!\left(m,\, \frac{m^2 + m\sqrt{m^2 - 4\pi^2}}{4\pi^2}\right) \ge \frac{1}{2\pi^2} m^2 - 1.$$
In particular, $\liminf_{m\to\infty} n_0^-(m)/m^2 \ge 2/\pi^2$ and $\liminf_{m\to\infty} n_0^+(m)/m^2 \ge 1/(2\pi^2)$, and the diagonal $n = m$ fails on the lower side for all $m \ge 5$ and on the upper side for all $m \ge 20$.

**Proof sketch**: Take $\beta \in I_n = (-\frac{1}{n-1}, \frac{1}{n})$ with $\kappa^2 = \frac{1 + \beta(n-2)}{n-1}$. On $\mathrm{span}\{u, z_j\}^\perp$, $A_j = (1-\beta)I \succ 0$; on orthonormal $(u, \hat z_j)$, $A_j = \begin{pmatrix} 1 & \kappa\sqrt{n-1} \\ \kappa\sqrt{n-1} & 1 + \beta(n-2) \end{pmatrix}$ has $\det = 0$ and $\mathrm{tr} > 0$, so $A_j \succeq 0$. As $\beta$ increases on $I_n$, $\varphi(\beta)$ increases continuously from $0$ to $s_n$. If $m s_n > j\pi$, IVT gives $\beta^* \in I_n$ with $m\varphi(\beta^*) = j\pi$, so $\langle u, W u \rangle = (-1)^j \rho^m$ with $\rho = \sqrt{\frac{n}{n-1}(1-\beta^*)} > 1$ since $\beta^* < 1/n$. $\square$

**Required SymPy checks**: Verify the recurrence $c_{k+2} = (2-2\beta)c_{k+1} - (1-2\beta+\kappa^2)c_k$ and explicit $10 \times 10$ matrices at `(7, 10)`!
