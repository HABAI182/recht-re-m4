# Duet Channel 17 (`m8-threshold-and-paper-audit`) — Full Report
URL: `https://claude.ai/duet/chan_01H62EMJ3cwnFY9AmspNgQcN`
Completed: `2026-12-22T09:13Z`

## Summary of Claims (to be independently verified in Python)

### PART 1A: Minimal NC-SOS level & pruned basis for $m = 8$
- **L8 (bare $M_4$ + length-$\le 3$ localizers) is provably unbounded** for $m = 8$ (both signs), via explicit ray $y + t z$ on degree 8; same proof kills $L_{2r+2}$ for every even $m = 2r+2$.
- **L9 forces $G_k^{44} = G_0^{44} = X$** in degree 9 (same structural reason $K_1 = K_0$ on cubic words at $m = 6$!).
- **Pruned length-4 bases**:
  - `abcd` alone is both necessary and sufficient for a finite bound!
  - `P0` (injective words $\le 4$): largest block `30`, 1,795 Gram entries, 1,301 equalities (583 after eliminating $G_k^{44} = G_0^{44}$).
  - `P1` (all $\le 3$ plus `abcd`): largest block `44`, 2,996 Gram entries, 2,070 equalities (1,352 after elim).
  - `P2` (`P1` plus `aabc, abac, abca`): largest block `71`, 7,211 Gram entries, 4,950 equalities (2,117 after elim).
  - `P3` (`P1` plus all 6 single-repeat): largest block `98`, 13,307 Gram entries.
  - Full L9: largest block `127`, 20,322 Gram entries, 13,531 equalities (2,788 after elim).

### PART 1B: New $S_n$-equivariant family on $1 \oplus S^{(n-1,1)} \oplus S^{(n-2,2)}$ ($\dim = \binom{n}{2}$)
- $A_i = I - \beta P + \beta n z_i z_i^T + \kappa\sqrt{n}(u z_i^T + z_i u^T) + \varepsilon(T_i + T_i^T)$ where $T_i z_l = w_{il}$ ($l \ne i$), $T_i z_i = 0$.
- $\sum A_i = n I$, PSD iff $(n-1)\kappa^2 \le 1 + \beta(n-2)$ and $\varepsilon^2 \frac{n-1}{n-2} \le 1 - \beta$ and $-\frac{1}{n-2} \le \beta \le 1$.
- Transfer recurrence ($W_{m,n} u = c_m u$):
  $c' = c - \kappa^2 s$, $s' = c + (1 - 2\beta) s - \mu^2 t$, $t' = s + t$, $(c, s, t)_0 = (1, 0, 0)$,
  with $\mu^2 = \frac{2n}{(n-2)(n-3)}\varepsilon^2$; at saturation $\kappa^2 = \frac{1+\beta(n-2)}{n-1}$, $\mu^2 = \frac{2n(1-\beta)}{(n-1)(n-3)}$.
- **Exact upper-side failures claimed ($\beta = 1/5$)**:
  - `(6, 6)`: `19216/15625 = 1.22982` ($\dim 15$)
  - `(7, 7)`: `15332/9375 = 1.63541` ($\dim 21$)
  - `(7, 8)`: `122432/109375 = 1.11938` ($\dim 28$)
  - `(8, 8)`: `972608/546875 = 1.77848` ($\dim 28$)
  - **`(8, 9)`**: `222973/156250 = 1.42703` ($\dim 36$; simplest $\beta = 0$ gives `65/64 > 1`!)
  - **`(8, 10)`**: `30926416/26796875 = 1.15411` ($\dim 45$)
  - Hence **$n_0^+(8) \ge 11$**! (At `(8, 11)` peaks near `0.951`.)
- **General theorem claimed**: For $m \ge 5, n \ge m$ and $n < \frac{3}{1 - \cos(2\pi/m)} = \frac{3}{2}\csc^2(\pi/m)$, $W_{m,n} \preceq I$ fails! Hence **$n_0^+(m) \ge \lceil 3/(1 - \cos(2\pi/m)) \rceil > \frac{3}{2\pi^2} m^2$ for every $m \ge 7$** (3× larger than the $\ell=2$ bound $\frac{1}{2}\csc^2(\pi/m)$ credited to Eriksson!).
- **Lower side at `(8, 14)`**: Zhong's family gives $-0.984726$ at $\beta = 1/17$; extra standard copies, $S^{(n-2,2)}$, and $S^{(n-2,1,1)}$ do not improve it to first order.

### PART 2: Hand audit of manuscript
- `(5, 5)` $2 \times 2$ witness (`-78624/78125`): confirmed correct (no sign flip).
- Finite-$m$ phase theorem: confirmed correct (note $\beta$ range follows from $m > 2\ell$ alone).
- $W_{5,5} \preceq I$: still open in our verified record (claimed by Eriksson; L5 at $n=5$ has 81 Gram entries / 51 equalities and can be settled in < 1 second locally!).
