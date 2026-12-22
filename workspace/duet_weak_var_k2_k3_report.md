# Duet Channel 10 (`weak-var-k2-proof-and-k3`) — Full Report
URL: `https://claude.ai/duet/chan_01NdNbX5M8QMiDymYCuP7ZKB`
Completed: `2026-12-22T05:19Z`

Part 1 now has two families where Conjecture S is proved: the two-cluster family (any $\beta, c^2, n$ and any multiplicities) and a new "star" family. Part 2 has a clean negative result: the $k=3$ analogue of Theorem A fails in Loewner order already at $n=3$, for equal-scale rank-1 projections. I worked everything by hand (no terminal), so please run the GPU checks I flag.

## PART 1: Conjecture S and rank-1 $k=2$
Notation: $P = \sum A_a^2$, $Q = \sum A_a^4$, $T = \sum_b A_b P A_b$, $W = T - Q$, $c = 1 - 1/n$.

### 1.0 Why S suffices, and three exact reformulations
- `[proved]` If $\langle W \rangle_\psi \le (n-1)\langle Q \rangle_\psi$ at a unit top eigenvector $\psi$ of $W$, then $\langle T \rangle_\psi \ge \frac{n}{n-1} \lambda_{\max}(W)$, so $\lambda_{\max}(W) \le c \lambda_{\max}(T)$.
- **(R1) Localized Theorem A `[exact]`**: Put $\xi_a = A_a \psi$. Then $S \iff \sum_a \langle A_a \psi, (P - n A_a^2) A_a \psi \rangle \le 0$.
- **(R2) Pair decomposition `[exact]`**: $(n-1)Q - W = \sum_{a<b} Z_{ab}$ with $Z_{ab} = A_a^4 + A_b^4 - A_b A_a^2 A_b - A_a A_b^2 A_a$. At rank 1, $\Delta := (n-1)\langle Q \rangle_\psi - \lambda = \sum_{a<b} [s_a p_a(s_a - s_b K_{ab}) + s_b p_b(s_b - s_a K_{ab})]$.
- **(R3) Stinespring / decoupling form `[exact]`**: Let $V: x \mapsto \sum_a e_a \otimes A_a x$, $\hat P_a = P - A_a^2$. Then $k=2$ conj $\iff \lambda_{\max}(\sum_b A_b \hat P_b A_b) \le \lambda_{\max}(\Phi(\frac{1}{n}\sum_a \hat P_a))$.

### 1.1 Two-cluster family: S is `[proved]`
$m_1$ copies of $u$ with weight $\alpha$, $m_2$ copies of $v$ with weight $\beta$, $n = m_1 + m_2$, $\gamma = |\langle u, v \rangle|^2 \in (0, 1)$.
$\mathrm{sign}\,\Delta = \mathrm{sign}[\alpha(\alpha - \beta\gamma) + r \beta(\beta - \alpha\gamma)]$, where $r = p_v/p_u \le 1/\gamma$.
Scaling $\alpha = 1 \ge \beta$: if $\beta \ge \gamma$, both terms $\ge 0$; else $\beta(1+\gamma) - \beta^2/\gamma \le \gamma(1+\gamma)^2/4 \le 1$. Equality iff $\gamma = 1, \alpha = \beta$. $\square$
Includes $m_1 = m_2 = 1$ (proves S for all rank-1 pairs at $n = 2$).

### 1.2 Star family: S is `[proved]`
$u$ with weight $1$, $w_j = \cos\theta\, u + \sin\theta\, e_j$ ($j = 1..m$) with weight $\beta \in (0, 1)$, $n = m+1$, $x = \cos^2\theta$.
$\psi \in \mathrm{span}(u, \hat g)$; reduces to $x(1-\beta) - \beta x^2 + \beta^2 \ge 0$ (concave on $[0, 1]$, values $\beta^2, (1-\beta)^2 \ge 0$). $\square$

### 1.3 Status of S & Fallback S+
- `[proved]` S holds for two-cluster, star, all rank-1 at $n=2$, equal-weight rank-1, commuting tuples, Theorem A regime.
- Open cheap GPU test: **S at general rank for $n=2$** ($\langle Z_{12}\rangle_\psi \ge 0$ at top of $A_2 A_1^2 A_2 + A_1 A_2^2 A_1$).
- Fallback `(S+)` `[proved sufficient, implied by S]`: compress $T$ to $\mathrm{span}(\psi, Q\psi)$.

### 1.4 General-rank obstructions
- Operator convexity / Schur / block Cauchy–Schwarz give Loewner conclusions (false at $n=2$).
- Pure CP-map / Stinespring arguments seeing only $\Phi$ fail (must use positivity of each $A_a$).

---

## PART 2: `weak-variance-conj` at $k = 3$

### 2.1 Exact normalized inequality `[exact]`
$R = \Phi^3(I)$, $Q_3 = \sum A_a^6$, $M = \sum_{a,b} A_a A_b A_a^2 A_b A_a$, $D_3 = \sum_{\text{distinct}} A_c A_b A_a^2 A_b A_c = R - \Phi(Q) - \sum_b A_b^2 P A_b^2 - M + 2Q_3$.
Conjecture: $\lambda_{\max}(D_3) \le c_3 \lambda_{\max}(R)$ with $c_3 = (n)_3 / n^3 = (1 - 1/n)(1 - 2/n)$ ($2/9$ at $n=3$, $3/8$ at $n=4$).

### 2.2 Theorem A analogue at $k=3$: `[disproved]` at $n=3$
Equal-scale rank-1 projections ($s \equiv 1$), $K_{12} = \mu$, $K_{13} = K_{23} = \kappa$: $c_3 \rho_3 - \delta_3 = \frac{2}{9}[1 + 4\kappa + 2\kappa^2 - 7\mu\kappa]$.
**Exact witness**: $\langle v_1, v_2 \rangle = 99/100$, $\langle v_1, v_3 \rangle = \langle v_2, v_3 \rangle = \sqrt{3}/2$ in $\mathbb{R}^3$. Gram det $= 0.0049 > 0$. Coeff of $\Pi_3$ in $c_3 R - D_3$ is $-\frac{821}{180000} < 0$. (Spectral form still holds: ratio $\le 0.2100 < 2/9$.)

### 2.3 Minimal NC-SOS level for $(3,3)$ and $(3,4)$
- Level 3 (deg 6) is provably useless `[proved]` (forces Loewner $D_3 \preceq c_3 R$, false by 2.2).
- **Level 4 (max deg 8)** is minimal:
  - $n=3$ moment blocks: `(3):23, (2,1):40, (1^3):18` (total 121); $A_a$-loc: `(2):22, (1,1):18` (40); $(I-R)$-loc: `(3):2, (2,1):1`. ~850 vars after reversal.
  - $n=4$ moment blocks: `(4):24, (3,1):50, (2,2):27, (2,1,1):35, (1^4):8` (total 341); $A_a$-loc: `(3):23, (2,1):27, (1^3):8` (85); $(I-R)$-loc: `(4):2, (3,1):1`. ~1900 vars after reversal.
