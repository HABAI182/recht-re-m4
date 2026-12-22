# Online-Verified Primary Citations (2026-12-22)

All entries below were verified online (plus full local LaTeX sources under `papers/` where marked).

1. **Recht & Ré (2012)** — LOCAL FULL SOURCE: `papers/1202.4184_src/amgm-tr.tex`
   - Authors: Benjamin Recht, Christopher Ré
   - Preprint title: *Beneath the valley of the noncommutative arithmetic-geometric mean inequality: conjectures, case-studies, and consequences* (`arXiv:1202.4184`)
   - Conference version (COLT 2012): *Toward a Noncommutative Arithmetic-Geometric Mean Inequality: Conjectures, Case-studies, and Consequences*, JMLR W&CP vol. 23, pp. 11.1–11.24, 2012.

2. **Israel, Krahmer & Ward (2016)**
   - Authors: Arie Israel, Felix Krahmer, Rachel Ward
   - Title: *An arithmetic-geometric mean inequality for products of three matrices*
   - Journal: *Linear Algebra and its Applications*, vol. 488, pp. 1–12, 2016 (`arXiv:1411.0333`).
   - Result: Proved the noncommutative AM–GM inequality for products of up to three matrices ($m \le 3$).

3. **Zhang (2018)**
   - Author: Teng Zhang
   - Title: *A note on the matrix arithmetic-geometric mean inequality* (preprint: *A note on the non-commutative arithmetic-geometric mean inequality*, `arXiv:1411.5058`)
   - Journal: *Electronic Journal of Linear Algebra*, vol. 34, pp. 283–287, 2018.
   - Result: Proved $m = 3$ for $n = 3k$ and proposed a stronger four-matrix sufficient inequality for $(m, n) = (4, 4)$.

4. **Lai & Lim (2020)**
   - Authors: Zehua Lai, Lek-Heng Lim
   - Title: *Recht–Ré Noncommutative Arithmetic-Geometric Mean Conjecture is False*
   - Venue: *Proceedings of the 37th International Conference on Machine Learning (ICML 2020)*, PMLR 119, pp. 5608–5617, 2020 (`arXiv:2006.01510`).
   - Result: Disproved the general Recht–Ré conjecture starting at $n = m = 5$ via noncommutative Positivstellensatz and SDP; verified $(m, n) = (4, 4)$ and $(4, 5)$ numerically via SDP (also verify exact wording inside `papers/2610.04874_src/mainV1.tex` and `papers/2612.13728_src/`!).

5. **Zhong (Oct 2026)** — LOCAL FULL SOURCE: `papers/2610.04874_src/mainV1.tex` (+ `main.bib`)
   - Author: Yimin Zhong
   - Title: *When the noncommutative AM-GM inequality holds*
   - Preprint: `arXiv:2610.04874` (October 2026).
   - Result: Proved the noncommutative AM–GM inequality holds for $n \ge 2\lceil m/2 \rceil^2$ (for $m = 4$, this yields $n \ge 8$; read `mainV1.tex` directly to verify exact theorem statement, hypotheses, and whether it covers complex Hermitian or real symmetric PSD matrices!).

6. **Zhao (Dec 2026)** — LOCAL FULL SOURCE: `papers/2612.13728_src/`
   - Author: Jinze Zhao
   - Title: *A Rank-One Counterexample to a Four-Matrix Operator-Norm Conjecture*
   - Preprint: `arXiv:2612.13728` (December 2026).
   - Result: Disproved Zhang's stronger sufficient four-matrix estimate (factor $1 + \sqrt{2}$) via four rank-one $2 \times 2$ PSD matrices, confirming the general $m = 4$ Recht–Ré inequality remained open.

## Corrections (step 4, 2026-12-21; checked against the arXiv sources, Crossref and PMLR pages)

- **Israel-Krahmer-Ward** prove a *different* inequality for m <= 3: the norms are inside both sums. It is not the case m = 3 of the first Recht-Re inequality.
- **Zhang** proves m = 3 only for n = 3k. The case m = 3 for all n >= 3 (and m = 2 for all n) is due to **Lai-Lim**.
- **Lai-Lim** at m = 4: floating-point SDP values only, for n = 4 (22.4746 <= 24) and n = 5 (80.2349 <= 120). They write that they suspect the inequality for all n >= 4.
- **Zhong** covers more than n >= 8 at m = 4. His second criterion, n sin^2(pi/(2m)) >= ceil(m/2) - 1 with n >= 2 ceil(m/2), gives n >= 4 + 2 sqrt 2 = 6.83, hence n = 7. The case not covered by any cited work is **n = 6 only**, not n = 6, 7. Published: Frontiers in Applied Mathematics 2 (2026), 25-48, doi:10.3934/fam.2026008.
- **Zhao**: the arXiv API gives the submission date 2026-08-11; cite with the year only.
- Added: Lean 4 (doi:10.1007/978-3-030-79876-5_37), Mathlib (doi:10.1145/3372885.3373824).
- WebSearch was denied. There was one arXiv keyword query, which showed no further m = 4 result. This is not a full literature search, so no priority claim is made.
