# Claude Duet Channel 1 Report — Recht–Ré `weak-variance-conj` ($k = 2, 3, 4$) & $m = 6$ Threshold

- **Channel**: `recht-re-weak-var` (`https://claude.ai/duet/chan_016oA2mCgNXQkBnQu57d17tN`)
- **Completed**: `2026-12-22T03:36:54Z`
- **Duet 24h Usage After Wave 1 (both channels)**: `$9.23 / $75.00 USD` (Pro weekly unchanged at `31%`)

---

## Verbatim Report

Here is the full report. The headline: someone else already disproved the second inequality at k = n = 10, I can push that failure down to k = n = 7, and m = 6 fails exactly at both n = 6 and n = 7. There's also a priority issue for the paper (Section 1.3).
All work was done by hand in this chat, with web search only (no terminal, no code run). Every result is labeled [proved], [exact] (finite exact arithmetic, checkable in seconds), [hand-numeric] (6-digit hand arithmetic; needs an exact re-check) or [conjecture].

### Recht–Ré: the symmetrized ("weak-variance") inequality for k = 2, 3, 4, and the m = 6 threshold

#### 0. Findings at a glance
- **Literature.** The second Recht–Ré inequality is a norm inequality. Known status: true for n = 2 (Recht–Ré), true for commuting matrices (Maclaurin), false at k = n = 10 (De Sa, NeurIPS 2020, exact, in dimension 10). I found no paper that proves or disproves it for k = 2 with n ≥ 3, or for k = 3 or k = 4. Lai–Lim (2020) and Zhong (2026) treat only the first inequality.
- **Structure [proved].** $E_{\mathrm{wr}} = \Phi^k(I)$ with $\Phi(X) = \frac{1}{n}\sum_a A_a X A_a$. It is not a function of $P_1 = \sum A_a$, and it is a function of $P_2 = \sum A_a^2$ only at the innermost layer.
- **k = 2, Loewner form: FALSE for every n ≥ 2 [exact].** An explicit 2×2 example is given below. Any proof therefore has to use the norm, so a plain "$E_{\mathrm{wr}} - E_{\mathrm{wo}} = \text{SOS}$" certificate cannot exist.
- **k = 2, norm form.** [proved] on the unital slice $\sum A_a^2 = nI$ (one-line SOS identity), for equal-height projections, and for commuting matrices. For general n ≥ 3 it is open. I believe it is true.
- **Local lemma, every k [proved].** Every all-equal tuple $A_a \equiv A$ (simple top eigenvalue) is a strict second-order local maximum of the ratio $\|E_{\mathrm{wo}}\|/\|E_{\mathrm{wr}}\|$. So counterexamples must be far from the equality manifold.
- **De Sa's family [exact recursion, hand-numeric values].** It collapses to a 2-variable recursion. The symmetrized inequality already fails at $(k, n) = (7, 7)$ (ratio $\approx 1.0224$), and also at $(8,8), (8,9), (9,9), (9,10)$ and $(10,10)$. The family provably cannot refute $k = 2$ or $k = 3$, and it stays below 1 for every $k \le 6$.
- **m = 6, first inequality [exact].** De Sa's first-inequality family gives exact failures at $n = 6$ (ratio $176/125 = 1.408$) and $n = 7$ (ratio $235/216 = 1.0880$). So $n_0(6) \ge 8$. The "unique failure at $n = m$" pattern of $m = 5$ does not repeat. My estimate is $n_0(6) = 9$ [conjecture]; one SDP run at $n = 8, 9$ settles it.
- **Priority alert.** A public GitHub repo (`github.com/lluiseriksson/recht-re-amgm-phase-diagram`) claims Theorems "$m = 4$ for all $n \ge 4$" (exact SOS for $4 \le n \le 20$, Zhong for $n \ge 8$) and "$m = 5$ holds iff $n \ge 6$", with Lean 4 checks of $(5,5)$ and $(4,4)$. Also check `lean4human` ("RechtReNoncommutativeArithmeticGeometricMean", dated 2026-12-11). Cite honestly and lead with what differs: one uniform rational-in-$n$ certificate for all $n \ge 4$ / $n \ge 6$ independent of Zhong, plus full all-$n$ Lean 4 kernel-verified proofs.

#### 1. Literature check (Part A.1)
- Recht–Ré (`arXiv:1202.4184`, COLT 2012), Conjecture 1, inequality (9):
  $$\left\|\frac{(n-k)!}{n!} \sum_{\text{distinct}} A_{i_k}\cdots A_{i_1} A_{i_1}\cdots A_{i_k}\right\| \le \left\|n^{-k} \sum_{\text{all}} A_{i_k}\cdots A_{i_1} A_{i_1}\cdots A_{i_k}\right\|.$$
- Known: $n = 2$ (Recht–Ré Appendix B), commuting (Maclaurin), false at $k = n = 10$ (De Sa, NeurIPS 2020).
- Open: $k = 2$ ($n \ge 3$), $k = 3$, $k = 4$.

#### 2. Structure & Explicit Möbius Expansions
- $E_{\mathrm{wr}}[k] = \Phi^k(I)$ where $\Phi(X) = \frac{1}{n}\sum_a A_a X A_a$.
- $k = 2$: $n^2 E_{\mathrm{wr}} = T_2 = \sum_b A_b P_2 A_b$, $n(n-1) E_{\mathrm{wo}} = T_2 - Q_4$.
- $k = 3$: $(n)_3 E_{\mathrm{wo}} = T_3 - \sum_c A_c Q_4 A_c - \sum_b A_b^2 P_2 A_b^2 - \sum_{b,c} A_c A_b A_c^2 A_b A_c + 2 Q_6$.
- $k = 4$: 15-partition palindromic Möbius expansion (verified at $A = I$: $n^4 - 6n^3 + 11n^2 - 6n = (n)_4$).

#### 3. $k = 2$ in depth
- Reduction: $\lambda_{\max}(W) \le (1 - 1/n)\lambda_{\max}(W + Q)$ where $W = \sum_{a \ne b} A_b A_a^2 A_b$, $Q = \sum A_a^4$.
- Loewner form FALSE for all $n \ge 2$: $A_1 = E_{11}$, $A_2 = \dots = A_n = J/4$ gives $(2,2)$-entry of $E_{\mathrm{wr}} - E_{\mathrm{wo}} = -1/(32 n^2) < 0$.
- Positive cases proved: unital slice $\sum A_a^2 = nI$ gives $I - E_{\mathrm{wo}} = \frac{1}{n(n-1)}\sum_a (A_a^2 - I)^2 \succeq 0$; equal-height projections $A_a = r P_a$ give $W \preceq (n-1)Q$; commuting matrices.
- Testable NC-SOS ansatz for $k = 2$: constraint $g := I - T/n^2 \succeq 0$ (degree 4) with degree-1 multipliers $f_r \in \operatorname{span}\{I, A_a, A_a A_b\}$ (words length $\le 6$ or $8$), $S_n$-symmetric, kernel-pinned on $A_a \equiv A$.

#### 4. Local lemma for every $k$ [proved]
Every all-equal tuple $A_a \equiv A$ (simple top eigenvalue) is a strict second-order local maximum of $\lambda_{\max}(E_{\mathrm{wo}})/\lambda_{\max}(E_{\mathrm{wr}})$:
$$\frac{\lambda_{\max}(E_{\mathrm{wo}})}{\lambda_{\max}(E_{\mathrm{wr}})} = 1 - \frac{\varepsilon^2}{(n-1)\mu^{2k}} \sum_{\text{nonmirror }\ell < \ell'} \mu^{2k-1-g}\left[\mu^{g-1}\operatorname{Var}(h) + \sum_j \nu_j^{g-1}\operatorname{Var}(p_{\cdot, j})\right] + O(\varepsilon^3).$$

#### 5. De Sa's family recursion (Symmetrized inequality)
- $u = \mathbf{1}/\sqrt{n}$, $z_j = \sqrt{n/(n-1)}(e_j - \mathbf{1}/n)$, $\rho = 1/(n-1)$, $A_j = I + \gamma(u z_j^T + z_j u^T)$, $B_j = A_j^{1/2}$ ($\sum B_j^2 = nI \implies E_{\mathrm{wr}} = I$).
- Recursion ($\gamma = 1$), start $(\alpha, C, N) = (1, 0, 1)$, repeat $k$ times with $\beta = -\rho C$:
  $$\alpha \leftarrow (\alpha + \beta)/\sqrt{2}, \quad C \leftarrow C + (\alpha + \beta)/\sqrt{2} - \beta, \quad N \leftarrow N + 2\alpha\beta.$$
- Hand-numeric hits ($N_k > 1$): **$(7, 7) \approx 1.0224$**, $(8, 8) \approx 1.1054$, $(8, 9) \approx 1.0063$, $(9, 9) \approx 1.1553$, $(9, 10) \approx 1.0679$, $(10, 10) \approx 1.1830$.
- For all $\gamma \in (0, 1]$, provably $N_3 < N_2 < 1$ (cannot refute $k = 2, 3$).

#### 6. Unital $k = 3$ identity
With $\sum A_a^2 = nI$, $X_a = A_a^2 - I$, $V = \sum X_a^2$:
$$(n)_3 (I - E_{\mathrm{wo}}) = (n-3)V + \sum_{a \ne c} A_c X_a^2 A_c + \sum_{b \ne c} A_c A_b X_c A_b A_c.$$

#### 7. Part B — Exact $m = 6$ lower bounds (First inequality)
- Recursion $(\alpha, C) \leftarrow (\alpha - \rho C, C + \alpha)$ from $(1, 0)$ gives exact failures:
  - $(6, 6)$: $|\alpha_6| = 176/125 = 1.408 > 1$;
  - $(6, 7)$: $|\alpha_6| = 235/216 \approx 1.0880 > 1$;
  - $(7, 7)$: $337/216$; $(7, 8)$: $448/343$; $(7, 9)$: $559/512$.
- Rigorous: $n_0(6) \ge 8$; conjecture: $n_0(6) = 9$ (check SDP at $n = 8, 9, 10$).

#### 8. Prioritized Actions
1. Exact $\mathbb{Q}(\sqrt{2})$ verification + Lean 4 check of $(7, 7)$ symmetrized failure (`HIGH_CEILING`).
2. SDP $\sup R_-(6, n)$ at $n = 8, 9, 10$ (`HIGH_CEILING`).
3. Check `lluiseriksson/recht-re-amgm-phase-diagram` & `lean4human` dates/scope (`HIGH_CEILING` risk control).
4. $k = 2$ symmetrized: SDP for $n = 3..10$ & $S_n$ certificate (`HIGH_CEILING`, brand-new open theorem!).
5. Unital $(3, 3), (3, 4), (4, 4)$ SOS probe (`HIGH_CEILING`).
