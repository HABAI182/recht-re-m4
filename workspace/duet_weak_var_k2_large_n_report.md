# Duet Channel 16 (`weak-var-k2-large-n-attack`) — Full Report
URL: `https://claude.ai/duet/chan_01R8jjTKpbNo7CGjJJBizD6L`
Completed: `2026-12-22T09:13Z`

## Summary of Claims (to be independently verified in Python)
1. **Refutation of `weak-variance-conj` at $k = 2$ for ALL $n \ge 52$** (plus perturbative $n = 50, 51$, and rank-1 at $n = 2056$):
   - Explicit counterexample at $n = 100$ ($d = 81$): $\mathbb{R}^{81} = \mathbb{R}\phi \oplus \mathbb{R}\eta \oplus F$ ($\dim F = 79$), $f_1,\dots,f_{80}$ regular simplex unit vectors in $F$.
     - Class 1 (80 rank-2 matrices): $A_b = \phi\phi^* + \sqrt{24.3}\, v_b v_b^*$? (Wait: check $s = 24.3$ vs $\sqrt{s}$ in `A_b^2 = \phi\phi^* + s v_b v_b^*`!) with $v_b = \frac{1}{3}\eta + \frac{\sqrt{8}}{3} f_b$.
     - Class 2 (20 rank-1 matrices): 10 copies each of $w_\pm w_\pm^*$ with $w_\pm = \frac{1}{\sqrt{10}}(3\phi \pm \eta)$.
     - Claimed exact values: $\lambda_{\max}(T) = 9820$, $\lambda_{\max}(W) \ge 9722 > 9721.8 = (1 - 1/100)\cdot 9820$ (ratio $0.9900204 > 0.99$, excess $2.04 \times 10^{-5}$).
   - Closed-form family ($m$ class-1, $N$ class-2, $n = m + N$, $y = 1 - q$, $p = m s x$):
     $T_\phi - n Q_\phi = N q [y(p - 2 N y) - m(1 + y)]$.
   - $n = 52$ witness: $m = 50, N = 2, x = 1/7, q = 1/250, p = 522/5$.
   - Rank-1 witness: $m = 256, x = 1/16, q = 1/4, p = 2.1, N = 1800, n = 2056$.
2. **Theorem L (Level-$r$ SDP characterization)**: Level-$r$ value equals $\sup\{\langle W \rangle_\phi : A_a \succeq 0 \text{ genuine matrices}, \|\phi\| = 1, \Pi_{V_{r-2}} T \Pi_{V_{r-2}} \preceq I\}$.
3. **Theorem C (Exact asymptotic rate)**: $1 - \rho_n = \Theta(n^{-3/2})$ (where $\rho_n = \sup \lambda_{\max}(W)/\lambda_{\max}(T)$), via Lemma K: $\frac{2}{\sqrt{n}+1} \le \kappa_n = \sup \lambda_{\max}(P)^2 / \lambda_{\max}(T) \le \frac{2}{\sqrt{n+1}+1}$? Wait: check direction of Lemma K (`\kappa_n` is $\sup \lambda_{\max}(P)^2/\lambda_{\max}(T) \in [\frac{\sqrt{n}+1}{2}, \frac{\sqrt{n+1}+1}{2}]$ -> verify exact formula!).
4. **Conjecture S disproved** at $n = 3, d = 2, r = 2$: $A_1 = \mathrm{diag}(1, 3)$, $A_{2,3} = \frac{1}{10}\begin{pmatrix} 9 & \pm 3 \\ \pm 3 & 1 \end{pmatrix}$ gives $\langle W \rangle_{e_1} = 6.192 > 2\langle Q \rangle_{e_1} = 5.6$.
5. **Theorem B**: If $\sum A_a = n I$ and $\sum A_a^2 \preceq 2 I$ (in $n^{-1/2}$ scaling: $\bar H = 0, H_a \succeq -I$), check exact statement.
6. **Level-3 cut for $29 \le n \le 49$**: Lemma K gives $P \preceq \sqrt{\frac{\sqrt{n+1}+1}{2}} I$ (check exact constant!) when $T \preceq I$, which is NOT in Level 3.
