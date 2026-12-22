# Claude Duet Channel 3 Report — Recht–Ré `weak-variance-conj` at $k = 2$ (All $n \ge 3$)

- **Channel**: `weak-var-k2-proof` (`https://claude.ai/duet/chan_01UxdPZjyq9GRc5JQPhSxeXx`)
- **Completed**: `2026-12-22T03:48:10Z`
- **Duet 24h Usage After Wave 2**: `$14.19 / $75.00 USD` (Pro weekly unchanged at `31%`)

---

## Verbatim Report

Setup: $A_a \succeq 0$, $P = \sum A_a^2$, $Q = \sum A_a^4$, $\Phi(X) = \sum_a A_a X A_a$, $T = \Phi(P) = \sum_b A_b P A_b$, $W = T - Q$. Target: $\lambda_{\max}(W) \le (1 - 1/n)\lambda_{\max}(T)$.

### 1. Exact Structural Identities (New, Rigorous)
Let $\mathcal{L}(X) = \sum_b (A_b X A_b - \frac{1}{2}\{A_b^2, X\})$ (Lindblad dissipator with Hermitian jump operators $A_b$).
- **Identity 1**: $T = P^2 + \mathcal{L}(P)$.
- **Identity 2**: $(1 - 1/n)T - W = \frac{1}{2n}\sum_{a,b}(A_a^2 - A_b^2)^2 - \frac{1}{n}\mathcal{L}(P)$.
- **Consequences**: $\operatorname{Tr}\mathcal{L}(P) = 0 \implies \operatorname{Tr} T = \operatorname{Tr} P^2$ and $\operatorname{Tr} W \le (1 - 1/n)\operatorname{Tr} T$ always; $\operatorname{Tr}(X\mathcal{L}(X)) = -\frac{1}{2}\sum_b \|[A_b, X]\|_{\mathrm{HS}}^2 \le 0$.

### 2. Theorem C (Exact $\mathcal{L}(P) = 0$ Locus)
If $[A_a, P] = 0$ for all $a$, then $\mathcal{L}(P) = 0$, so $W \preceq (1 - 1/n)T$ in Loewner order (hence $k = 2$ holds). Generalizes the unital slice $P = nI$.

### 3. Main Candidate Proof Route — Conjecture `R2-op` (Degree-6 Loewner!)
Choose $\rho(v) = P^{1/2} v v^* P^{1/2} / \langle v, P v \rangle$ (valid on $\operatorname{ran} P$, since $A_a^2 \preceq P$).
- **Conjecture R2-op**:
  $$P^{1/2} W P^{1/2} \preceq \left(1 - \frac{1}{n}\right) \Phi(T).$$
- **Proof that R2-op $\implies k = 2$**: Since $\Phi$ is positive and $\Phi(I) = P$, $\Phi(T) \preceq \|T\| P$, hence $P^{-1/2}\Phi(T)P^{-1/2} \preceq \|T\| I$, giving $W \preceq (1 - 1/n)\|T\| I$.
- **Weaker sufficient scalar form (`R2-scalar`)**: $\langle v, W v \rangle \langle v, P v \rangle \le (1 - 1/n) \langle v, \Phi(T) v \rangle$ for all unit $v$.
- Survived hand checks on: commuting tuples, equal tuples, $n = 2$ rank-1 projections, AND the $n = 3$ Loewner counterexample $A_1 = E_{11}, A_2 = A_3 = J/4$ (where $M = \frac{2}{3}\Phi(T) - P^{1/2} W P^{1/2} \approx \begin{pmatrix}0.58125 & -0.00625 \\ -0.00625 & 0.10625\end{pmatrix} \succ 0$!).

### 4. Moment-SDP Spec (Dual to NC-SOS)
- Level 2 is provably vacuous (pseudo-moment gives objective $1 > 1 - 1/n$).
- Minimum nontrivial level is **Level 3** (moment matrix on words of length $\le 3$, localizer for $I - T$ on words of length $\le 1$, localizers for $A_a$ on length $\le 1$ or $\le 2$, $S_n$-symmetric, kernel pinned at $A_a = n^{-1/2}$).
