# Duet Channel 12 (`m7-ncsos-and-threshold`) — Full Report
URL: `https://claude.ai/duet/chan_01RmESz7MUHYfMW3S6Neb7Dv`
Completed: `2026-12-22T05:36Z`

## PART 1: $S_n$-reduced NC-SOS feasibility for $m = 7$

### 1.1 Degree bookkeeping: L7 is minimal, L8 adds nothing `[proved]`
- Bare squares are redundant: $g^* g = \frac1n \sum_{k=0}^n g^* A_k g$.
- **L7** ($A_k$-localizers $k=1..n$ + $A_0$-localizer on words of length $\le 3$) reaches degree 7 — the EXACT degree of $W_7$.
- **L8** (bare $M_4$ + length-$\le 3$ localizers) is **EXACTLY as strong as L7** `[proved]` (in the free algebra, degree-8 diagonal terms $u^r u$ force every degree-4 multiplier $g_i^{(4)} = 0$). Next meaningful level is **L9** (length $\le 4$ localizers, 13,531 orbits, largest block `127×127`).

### 1.2 Exact orbit counts (up to $S_n$ and reversal, $n \ge L$)
- $L = 0..9$: `1, 1, 2, 4, 11, 32, 117, 468, 2152, 10743`; cumulative: `1, 2, 4, 8, 19, 51, 168, 636, 2788, 13531`.
- **L7 has 636 orbits** — IDENTICAL to our $m = 6$ L7 (`1,008` Gram entries, largest block `28×28`)!
- Objective is a single orbit: $\langle \psi, W_7 \psi \rangle = y_{abcdefg}$ (the all-distinct length-7 orbit!).

### 1.3 Feasibility & $m = 5 \leftrightarrow m = 7$ analogy
- **L7 for $m = 7$ is literally the SAME SDP as $m = 6$ L7 with one different objective column!** Solves in **~0.3–1 second per $n$**!
- Exact De Sa margins $1 + a_7(n)$:
  - $n = 7$: $-337/216$ (fails)
  - $n = 8$: $-64/49$ (fails)
  - $n = 9$: $-559/512$ (fails)
  - $n = 10$: $-664/729$ (margin `8.9%` — De Sa crossing $n^* \approx 9.48$)
  - $n = 11$: $-757/1000$ (margin `24.3%`)
  - $n = 12$: $-832/1331$ (margin `37.5%`)
- Prediction: L7 very likely certifies $n \ge 11$ (and might even certify $n = 10$!); if $n = 10$ has a small gap, L9 (`127×127`) is the fallback.

---

## PART 2: Upper-side threshold & small-dim witnesses for $m = 7$
- Exact perturbative expansion $A_j = I + B_j, \sum B_j = 0$: $W_7 = I - 21 \frac{\sum B^2}{(n)_2} + 70 \frac{\sum B^3}{(n)_3} + \dots$. Spin-$\frac12$ has $B^3 = B \implies e_3 = 0$ (poor for upper side); spin $\ge 1$ is needed.
- **Closed-form $\mathbb{Z}_n$-covariant frames**: $F \subset \mathbb{Z}_n, |F| = d$, correlation matrix $K \succeq 0$ unit diagonal, $A_j = D^j K D^{-j}$. $W$ is diagonal in frequency basis!
  - $d=2$ spin-$\frac12$ ring gives $W_7 = -31/60, -8/15, -1/2, -4/9, -137/360$ for $n = 7..11$ (no violation).
- **Exact upper-side seeds for `(7, 7)`**:
  - `U1`: Fano ETF ($F = \{0,1,3\} \subset \mathbb{Z}_7$, $d=3$, and complement $F = \{2,4,5,6\}$, $d=4$).
  - `U2`: Spin-1 on 7-point spherical 2-design (triangle at $z = 2/3$ + square at $z = -1/2$).
  - `U4`: Octahedral padding ($A_{1..6} = \frac{7-\varepsilon}{6}$ times the `81/80` spin-1 octahedron, $A_7 = \varepsilon I$).
- **Exact lower-side seeds for `(7, 10)`**:
  - `L1`: De Sa neighborhood + slack $A_0 \ne 0$; `L2`: $\mathbb{Z}_{10}$-covariant frames ($d=3,4,5$); `L3`: Spin-$3/2$ pentagonal antiprism ($z = \pm 1/\sqrt{3}$, twist $\pi/5$); `L4`: Spin-$\frac12$ two-ring.

---

## PART 3: Literature priority check for $m = 7$ (Dec 22, 2026)
- **NO public claim anywhere of any $m = 7$ threshold below Zhong's $n \ge 32$ (`arXiv:2610.04874`, Thm 1.2)!**
- Zhong also conjectures asymptotic constant $4/\pi^2$ and cites B. Peng (`arXiv:2607.22620`) for near-identity $m = n$.
- Liu (`arXiv:2611.07649`) is expected-norm (NOT Recht–Ré operator form).
- Note to check `McBMcResearch/L4H-20261211-200014-0B6A-NoncommutativeArithmeticGeometricMeanEqualCountAndOrder` for diagonal `(m, m)` before claiming `(7, 7)`.
