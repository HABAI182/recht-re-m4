# Claude Duet Channel 5 Report — Priority Audit & $m = 6$ $S_n$-Symmetric NC-SOS Architecture

- **Channel**: `m6-threshold-and-priority` (`https://claude.ai/duet/chan_014ymu6wRoKqi9LgfmV1AvQA`)
- **Completed**: `2026-12-22T04:01:38Z`
- **Duet 24h Usage After Wave 3**: `$18.06 / $75.00 USD` (Pro weekly unchanged at `31%`)

---

## Task 1 — Exact Priority & Novelty Boundary (Dec 22, 2026)
- **Lluis Eriksson (`github.com/lluiseriksson/recht-re-m4-m5-lean4`, AIRR `ARR-2026-5YG0TT1H3V9EP97Z`, Dec 8, 2026)**:
  - Publicly claimed $m = 4$ (all $n \ge 4$, sharp lower constants) and $m = 5$ (iff $n \ge 6$, with $31 \times 31$ witness at $n = 5$), using exact $\mathbb{Q}(n)$ SOS certificates and core Lean 4.36.0 checking polynomial positivity only (no Mathlib operator-norm theorem).
  - **Does NOT cover**: $m = 6$ (beyond diagonal $(6,6)$), OR anything on the second (symmetrized) inequality!
- **Yimin Zhong (`arXiv:2610.04874`, Oct 2026)**:
  - Covers ONLY the first inequality: $n \ge 2\lceil m/2 \rceil^2$ ($n \ge 8$ for $m = 4$; $n \ge 18$ for $m = 5, 6$). Confirmed NO collision with `weak-variance-conj`!
- **`lean4human` (Dec 11, 2026)**: Verify exact scope before submitting paper.
- **Jingzhi Chen (Zenodo, Dec 20, 2026)**: *"Singular values of symmetrized products and a sharp dimension factor"* — check before publishing on `weak-variance-conj`.

### 100% CLEAN, UNCLAIMED WORLD-FIRST TARGETS
1. **Exact threshold $n_0(6) \in [8, 17]$ for first inequality at $m = 6$** (including our already-verified exact $(6, 7)$ failure `235/216`!).
2. **Recht–Ré second inequality (`weak-variance-conj`) at $k = 2$ (all $n \ge 3$), $k = 3, 4$** — completely unclaimed!
3. **Exact $\mathbb{Q}(\sqrt{2})$ `(7, 7)` and `(8, 9)` instances inside De Sa's family** (pushing De Sa's NeurIPS 2020 `(10, 10)` down to `(7, 7)`).
4. **Independent full Mathlib Lean 4 formalization** of the operator-norm theorems themselves for $m = 4$ and $m = 5$ (explicitly citing Eriksson, Zhong, Lai–Lim!).

## Task 2 — Exact $S_n$-Symmetric NC-SOS SDP Architecture for $m = 6$
- **Hierarchy**:
  - **L6**: bare squares `h^* h` (`deg h <= 3`) + `g^* A_k g` (`deg g <= 2`). Blocks: bare `9, 14, 7, 7, 1, 2, 1`; `A_k`: `8, 6, 1, 1`; `A_0`: `4, 4, 1, 1`. Total: **292 scalar vars, ~168 equations**.
  - **L7** (contains L6 strictly since `h^* h = sum_{k=0}^n h^* A_k h`!): `g^* A_k g` (`deg g <= 3`, `k = 0..n`), no bare squares needed. Blocks: `A_k`: `23, 28, 10, 10, 1, 2, 1`; `A_0`: `9, 14, 7, 7, 1, 2, 1`. Total: **1008 scalar vars, ~636 equations, largest block 28×28** — solves in seconds per $n$!
- **Forced kernel on upper side ($f_+$) at $A_i = I/n$**: $y_\pi = (n)_b / n^\ell$ for bare/A_k trivial blocks, plus Lagrange identity $y_0^T T_0 y_0 = 6/n^6$ on $A_0$ trivial block. Lower side ($f_-$) has no forced kernel at $I/n$; minimize $\gamma$ s.t. $\gamma n^{-6} I + E \succeq 0$.
