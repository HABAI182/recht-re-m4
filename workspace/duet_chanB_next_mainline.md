# Claude Duet Channel B — Next Flagship Open Problem Selection (Dec 2026) & Phase-0 on Refined BMV
- **URL**: `https://claude.ai/duet/chan_01YGoboXZzVky5rePLL5iKZs`
- **Harvested**: 2026-12-23 11:53 UTC+8
- **Status**: COMPLETED

## Part 1. Verdict & Dec 2026 Anti-Collision Audit
| Rank | Target | Resolves by | Duet judgment |
|---|---|---|---|
| **1** | **Hägele's Refined BMV lower bound, all `(n,m)`** | Uniform PSD-kernel proof | ~15% proof, <2% counterexample |
| **2** | **Absolutely PPT = absolutely separable** | Finite counterexample or 2-qutrit proof | ~4% CE, 5% 2-qutrit proof |
| **3** | **Quantum Zhang–Yeung, 4 parties** | One finite state | ~5% CE, 1% proof |
| **4** | **Marcus–de Oliveira, `n >= 5`** | Proof | ~3% at `n=5`, <=1% all `n` |

### Marcus–de Oliveira Audit (Dec 22, 2026)
- `arXiv:2611.00632` is Hopf superalgebras; Hexagon `2611.00632v1` is Banica's almost Hadamard conjecture — drop from MDO notes.
- **Huang (`arXiv:2612.30246`, Dec 18, 2026)**: claims MDO for every `n` when either spectrum lies on a circle or line (covers any matrix with `<= 3` distinct eigenvalues).
- **Asiryan (`arXiv:2612.28466v2`, Dec 18, 2026)**: claims `n = 4` for real normal pairs only.
- **Petkov (`hexagonmath.org/pdf/2612.01995v1`)**: reports Eriksson (Dec 8) refuted `M(U(n)) <= conv M(O(n))` for every `n >= 6`, leaving only `n = 5` undecided.

### Ruled Out by 2026 Claims
- PPT-squared (disproved, and for every power `k`: `arXiv:2612.27195v1`)
- Two-copy undistillability of Werner states (`2607.21367`, `arXiv:2607.23416`)
- Erdős Problem 23 `n^2/25` (public proof candidate `github.com/khanukov/erdos23`)
- Generalized Böttcher–Wenzel (`arXiv:2609.23520`)
- Convex geometry: OpenAI math-explorer release lists Mahler, log-Brunn–Minkowski, B-conjecture, Gaussian propeller, isotropic simplex; sausage conjecture `d >= 5` has Dec 7 claim.

---

## Part 2. Top 4 Ranked Candidates
1. **Hägele's Refined BMV Lower Bound (Open Quantum Problem 40)**:
   - Statement: For all Hermitian `alpha, beta in M_d(C)` and all `n, m >= 1`, the average of `Tr w(e^alpha, e^beta)` over all `C(n+m, n)` words with `n` copies of `e^alpha` and `m` copies of `e^beta` is `>= Tr e^{n alpha + m beta}`.
   - Matching upper bound is FALSE (Cha & Lee, `arXiv:2603.19927`).
   - Recent finite cases claimed: `min(n,m) <= 3` & `(4,4)` (Correia, Dec 17, Zenodo `25344301`), `(8,4)` (Ma & Zhang, Zenodo `24657210`), `(9,4)` & `(10,4)` (Dec 21, Zenodo `25467580`). Nothing claims all `(n,m)` or any case with `min(n,m) >= 5`.
   - 48h stop-loss: stop if neither an exact `(5,5)` certificate nor a pattern in `n` at `m=5` emerges, or if an all-bidegree proof appears.
2. **Absolutely PPT = Absolutely Separable (Open Quantum Problem 15)**:
   - Open including `3 x 3`. Recent partial progress: Yu (Nov 29, Zenodo `24658450`), Tran (`arXiv:2611.01306`), Correia (Dec 17, Zenodo `25362643`).
3. **Quantum Zhang–Yeung Inequality (4 parties)**:
   - Open for 4 parties; 5-party conditional version fails by `2.9e-4` (`arXiv:2612.03820v1`, Dec 2026).
4. **Marcus–de Oliveira (`n >= 5`)**:
   - Only `T4` (`M(U(5)) <= conv M(O(5))`) worth testing; ranked #4.

---

## Part 3. Phase-0 Cross-Domain Reconnaissance on Refined BMV
- Setup: eigenvalues `x_i` of `A = e^alpha`, `B = e^beta` in that basis; `H_n(x_1..x_m) = h_n(x) / C(n+m-1, n) = E_{D ~ Dir(1^m)}[(sum D_j x_j)^n]`. Stronger form (implies BMV via Araki–Lieb–Thirring & Lie–Trotter):
  `A_{n,m}(A, B) := sum_{i_1..i_m} B_{i_1 i_2} ... B_{i_m i_1} H_n(x_{i_1}, ..., x_{i_m}) >= Tr(A^{n/m} B)^m`.
- **Reformulation A (Theorem 1)**: With-replacement holds trivially via operator concavity of `log`; Hägele's conjecture is the without-replacement counterpart (same structural gap as Recht–Ré!).
- **Reformulation B (Theorem 2 — hidden reflection `n <-> -m-n`)**: For `m >= 2` and `0 < p < m`, the inequality REVERSES (`A_{-p, m}(A, B) <= Tr(A^{-p/m} B)^m`) via Feynman integral `H_{-p}(x) = c int_0^inf z^{p-1} / prod_j (1 + z x_j) dz` and ALT! Natural atoms: `prod_j (1 + z x_j)^{-1}`.
- **Reformulation C (Lemma 3 — reflection-axis PSD-kernel certificate)**: Let `K(x) = H_n(x) - prod_j x_j^{n/m}`. Cut the `m`-cycle along a reflection axis (`m` odd: vertex-edge; `m` even: vertex-vertex + edge-edge). Any dihedral average of PSD half-path kernels `F_u(p, q)` equaling `K` proves `A_{n,m}(A, B) >= Tr(A^{n/m} B)^m` for EVERY `B >= 0` in EVERY dimension!
- **Numerical feasibility**: Feasible (`s <= 1e-7`) in ALL 19 tested cases including open `(5,5), (6,5), (7,5), (12,5), (6,6), (7,6), (8,6), (9,6), (7,7), (10,7), (8,8)`!
- **Quantitative commutator remainder**: Near commuting pairs `K ~ c_* sum (log x_j - mean)^2` with `c_* = n(n+m)/(2m(m+1))`; subtracting `1.2 c_*` gives infeasible `s = 0.046..0.14`, while `0.5 c_*` stays feasible!
- **Dead ends to skip**: `F = K` directly fails; standard NC-SOS fractional powers fail at `(3,3)` and `(5,5)`; convexity/monotonicity in `n` at fixed `C` fails from `m = 6`; double precision gives false violations at `m = 7` (need >= 200 bits for any falsifier).
