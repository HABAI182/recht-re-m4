# Claude Duet Channel 3 Follow-Up — Recht–Ré `weak-variance-conj` at $k = 2$ (Report 2)

- **Channel**: `weak-var-k2-proof` (`https://claude.ai/duet/chan_01UxdPZjyq9GRc5JQPhSxeXx`)
- **Completed**: `2026-12-22T04:01:38Z`
- **Duet 24h Usage After Wave 3**: `$18.06 / $75.00 USD` (Pro weekly unchanged at `31%`)

---

## Key New Results
1. **Rank-1 Exact Gram Reduction (`Lemma 1.1` & `Lemma 1.2`)**:
   - With $A_a = x_a x_a^*$, $r_a = \|x_a\|^2$, $s_a = r_a^2$, $N$ unit-diagonal normalized Gram, $K = N \circ \bar N$:
     - $k = 2$ at rank 1 $\iff \lambda_{\max}(\Omega_W^{1/2} N \Omega_W^{1/2}) \le c \cdot \lambda_{\max}(\Omega_T^{1/2} N \Omega_T^{1/2})$ with $\omega^T = s \circ (Ks)$, $\omega^W = s \circ ((K-I)s)$.
     - `R2-op` at rank 1 $\iff \Gamma^{1/2} \operatorname{diag}((K-I)s) \Gamma^{1/2} \preceq c \cdot \operatorname{diag}(K(s \circ Ks))$ where $\Gamma = S^{1/2} N S^{1/2}$.
   - **Explanation of rank-1 vs rank-2 dichotomy**: At rank 1, $P^{-1/2}\Phi(T)P^{-1/2}$ is unitarily diagonal in the atom basis; at rank $\ge 2$, $A_b P A_b$ mixes distinct-eigenvalue directions inside $\operatorname{ran} A_b$. Predicts `R2-op` STILL holds for scaled rank-2 projections $A_a = r_a \Pi_a$!
2. **Two New General-Rank Operator Certificate Candidates**:
   - **Route A (Iterated $R(k)$)**: $\Phi^k(I)^{1/2} W \Phi^k(I)^{1/2} \preceq c \, \Phi^k(T)$ (valid sufficient condition for every $k \ge 0$!).
   - **Route B (Perron Limit $R_\infty$)**: Let $Z \succeq 0$ be the Perron eigenmatrix $\Phi(Z) = \rho(\Phi) Z$. Then $\lambda_{\max}(W) \le c \cdot \rho(\Phi) \frac{\operatorname{Tr}(Z P)}{\operatorname{Tr}(Z)}$ implies $k = 2$! Passed all hand checks including the Loewner counterexample.
   - **Bhatia–Kittaneh termwise bound**: Refuted for $n \ge 3$ by scalars $B = (1, 1, 0)$ ($3 > 8/3$).
3. **Complete $S_n$-Reduced Level-3 NC-SOS / Moment SDP Spec**:
   - Blocks of $\sigma_0$ (length $\le 3$): for $n \ge 6$, sizes `9, 14, 7, 7, 1, 2, 1` (at $n = 3$: `9, 13, 5`; at $n = 4$: `9, 14, 6, 7, 1`).
   - $A_a$-localizer ($S_{n-1}$, length $\le 2$): sizes `8, 6, 1, 1`.
   - $(1 - T)$-localizer (length $\le 1$): sizes `2, 1`.
   - Kernel pinned at $A_a = n^{-1/2}$ in trivial blocks of $\sigma_0$ and $A_a$-localizer.
