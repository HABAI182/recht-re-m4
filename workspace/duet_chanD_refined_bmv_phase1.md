# Claude Duet Channel D — Refined BMV Phase-1 (`(5,5)`, `(6,6)`, `(8,8)` & Uniform `N0 + N2/sigma^2` Pattern)
- **URL**: `https://claude.ai/duet/chan_01656soqPyYkps7ANBrZidPy`
- **Harvested**: 2026-12-23 13:08 UTC+8
- **Status**: COMPLETED (unreferenced / unrefereed AI-computed proofs; exact stdlib checks pass!)

## Priority Audit (Dec 23, 2026)
- Hägele (Oct 29, `arXiv:2611.00129`): `min(n,m) <= 2` all `d`, `d <= 2` all `(n,m)`, `d = 3` with `n+m <= 7`.
- `anshM123/OQP-40` (Oct 8–11): `min(n,m) <= 3`, `(4,4)`, `(4,6)`, `(n,4)`.
- Eriksson (Dec 11–12): `bmv-m3-cauchy-schur` (`(n,3)`), `bmv-m5-oqp40-resolution` (`(5,5)` and `n+m <= 10`), `bmv-m6-oqp40-indefinite-hermitian` (`(6,6)` and `m=6` cases), `bmv-universal-oqp40-lean4` (title mentions `n+m=20`; visible certs `(10,4),(12,4),(14,4),(16,4)` — needs verification whether `(8,8)` is covered).
- DelicateNorman (Dec 15, `OpenRSI-Foundation/physics-commons#1203`): all `(n,3)` and `(3,n)`.
- Correia (Dec 17, Zenodo `25344301`): `min(n,m) <= 3`, `(4,4)`.
- Zhang & Ma (Dec 22, Zenodo `25467580`): `(9,4)`, `(10,4)`.
- **Open window**: ALL `(n,m)`, uniform even `m`, `(8,8)` (pending check of `bmv-universal-oqp40-lean4`), `(7,7)`, `(5,6)`, `(10,5)`, `(12,6)`.

## Proved Structural Theorems
- **Reflection-axis Lemma**: Dihedral average of PSD half-path kernels equals `K = h_n/C(n+m-1,n) - (x_1...x_m)^{n/m}` implies `A_{n,m}(A,B) >= Tr(A^{n/m} B)^m` for all `B >= 0` in every dimension.
- **Theorem A**: At `m = 3`, `F_p(p, .) = 0` and `F_u(p, p) = 3 K(u, p, p)` are forced, so `Tr F` is invariant across all solutions.
- **Theorem B**: For odd `m`, `F` cannot be a finite sum of power monomials (even fractional powers).
- **Theorem C**: At `(3,3)`, polynomials over powers of `sigma = x_1+x_2+x_3` cannot work (need Cauchy denominators like `p+q`).
- **Closed `m=3` formulas & exact gap integral identities**: `(1,3)`, `(2,3)`, `(3,3)` proved; exact integral identities for `A_{1,3} - Tr(A^{1/3}B)^3` and `A_{3,3} - Tr(AB)^3`.

## Exact Rational Certificates Produced
- **`(5,5)`** (independent rediscovery of Eriksson Dec 12): 5 small rational Gram blocks (sizes `10, 7, 7, 3, 3`), universal pairwise-sum denominator `prod (x_i+x_j)`, 2,416 monomials, 0 mismatches, all PD.
- **`(6,6)`** (independent rediscovery with simpler denominator `sigma^2`): `K = N0 + N2 / sigma^2`, 1,287 monomials, 0 mismatches, all PD.
- **`(8,8)`** (**potentially NEW**, pending check of `bmv-universal-oqp40-lean4`): `K = N0 + N2 / sigma^2`, Gram sizes `27,22,9,7,9,7` (`N0`) and `46,41,24,19,13,14` (`N2`), 19,448 monomials, 0 mismatches, all 12 blocks pass exact integer elimination; checked to `1e-57` on random complex pairs. (Saved in Duet channel folder `bmv/ecert_8_8.pkl`.)
- **256-bit falsifier**: 0 violations across 14,500+ evaluations on `(5,5), (6,5), (7,5), (6,6), (8,8)`.

## Key Open Conjecture for Wave 3
For every even `m`, does `h_m / C(2m-1, m) - x_1...x_m = N0 + N2 / sigma^2` hold uniformly with `N0, N2` averages of polynomial PSD half-path kernels? (Test `(10,10)` + decode the exact forced relations across `m = 4, 6, 8`!)
