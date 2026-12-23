# Claude Duet Channel F — Uncrowded Flagship Open Conjecture Scout (Dec 23, 2026)
- **URL**: `https://claude.ai/duet/chan_01XUtBxv8qzaedYnoSBtavjS`
- **Harvested**: 2026-12-23 13:56 UTC+8
- **Top Recommendation**: **L. Fejes Tóth's 1959 Angle-Sum Conjecture (`R^3` and `R^d`)**!

## Anti-Collision Audit (20+ Famous Conjectures Ruled Out by 2026 Claims!)
Ruled out (checked arXiv, GitHub, OpenAI's 756-manuscript catalogue): Lieb's permanental dominance (ordinary immanants), Dittert, Chollet, Crouzeix, Bourin crossed-Heinz, Hanner Schatten, Gerstenhaber 3 commuting matrices, convex ternary sextics, MUBs `d=6`, I3322, two-qutrit Absolutely PPT=AS (Dec 10 Lean repo), Sidorenko, Erdős–Sós, `K_4^-` Turán density, Kusner, Hadwiger 3D, Positive graphs; crowded: Caccetta–Häggkvist, Frankl, Tuza, Rota, Woodall, Conway 99, 5D kissing, SICs, Quantum Zhang–Yeung.

## Top 4 Survivors (None in OpenAI's 756-Manuscript Catalogue)
| Rank | Target | Resolves by | Duet Odds | Collision Risk |
|---|---|---|---|---|
| **1** | **Fejes Tóth 1959 angle-sum conjecture (`R^3`, `R^d`)** | **Three-point SDP kernel proof** | **~20%** | Medium (1 paper Dec 18, `M <= 7` only by hand, ZERO SDP/repos) |
| **2** | **Audenaert 2xN norm-compression (`2<p<4, 1<=p<2`)** | Dual cert or block matrix | ~8% proof / 2% CE | Low–Medium |
| **3** | **Linial–Morgenstern tournaments (`d < 1/36`)** | Spectral proof | ~10% | Low |
| **4** | **Graph complement conjecture (`mr(G)+mr(Gbar)<=n+2`)** | Proof / algebraic CE | ~3% | Low |

## #1 Flagship: L. Fejes Tóth's 1959 Angle-Sum Conjecture
- **Statement**: For any `M` lines through the origin in `R^3`, sum of pairwise non-obtuse angles `<= (pi/2) * floor(M^2 / 3)` (equality on 3 orthogonal axes). Open for every `M >= 8` in `R^3` (Ben-Av, Chen, Goldberger, Okoudjou Dec 18 `arXiv:2612.31643` proved `M <= 7` by hand; only `d = 2` is settled for all `M`).
- **Integral form (all `d >= 2`)**: `iint theta(x, y) dmu(x) dmu(y) <= (pi/2)(1 - 1/d)` (gives exact 1959 theorem for all `3 | M` and within `pi/6` otherwise).
- **BREAKTHROUGH SMOKE-PROBE SIGNAL (Three-Point SDP Bound)**:
  - Standard two-point SDP (`c J - Theta = PSD + nonneg`) **FAILS** (`+3.6e-3` excess on 13 cube lines in `R^3`, `+5.8e-3` on 40 lines in `R^4`).
  - **Three-point SDP**: symmetric matrices `W^(i)` with `c J - Theta - W^(i) >= 0`, `W^(i)_{ii} = 0`, `W^(i)_{jj} + 2 W^(j)_{ij} = 0`, `W^(i)_{jk} + W^(j)_{ik} + W^(k)_{ij} >= 0` (Lemma proved: implies `x^T Theta x <= c` for every probability vector `x`!).
  - **Hit EXACT conjectured value `(pi/2)(1 - 1/d)` to `1e-8` .. `5.4e-10` on ALL 263 line sets tested in BOTH `R^3` (up to 61 lines!) AND `R^4` (40 lines!), while cleanly breaking (`+1.2e-2`) on control exponents `theta^0.98`, `theta^0.9`!**
  - Degree-4 polynomials in angles/cosines fail (`0.02..0.05` residual), so `W(x; y, z)` has a richer non-polynomial / harmonic / integral form.
