# Duet Channel 9 (`m6-uniform-and-unified-paper`) — Full Report
URL: `https://claude.ai/duet/chan_0149zN4qHYhxBZMwczx612EW`
Completed: `2026-12-22T05:10Z`

Here's the full memo. Three corrections come first, because they change what the paper can claim.

# Recht–Ré m = 6 uniform certificates, rational weak-variance counterexamples, and the unified paper

## 0. Three things to fix before anything else
1. **Lai–Lim already disproved `(m, n) = (5, 5)`.** `arXiv:2006.01510` says the first conjecture "is false as soon as $m = n = 5$". Your $m = 5$ result is still new as an exact threshold (holds iff $n \ge 6$) with an exact Gaussian-integer witness, but the $n = 5$ failure itself is theirs.
2. **Eriksson's public $m = 4$ and $m = 5$ claims come before yours.** The repo `lluiseriksson/recht-re-m4-m5-lean4` and AIRR record `ARR-2026-5YG0TT1H3V9EP97Z` (Dec 8, 2026) claimed $m = 4$ for all $n \ge 4$ and $m = 5$ iff $n \ge 6$, in core Lean 4.36 with no Mathlib. The paper can't call $m = 4$ or $m = 5$ "world-first". What it can claim is an independent proof plus the first formalization against Mathlib's Euclidean operator norm.
3. **`W_6 -> B^6` up to `O(1/n)` is not uniform.** It holds only when every $X_i = A_i/n$ is small, not just when $n$ is large. Section 1.2 gives the exact statement.

Normalization used throughout (matches Zhong and Lai–Lim): $A_i \succeq 0$, $X_i = A_i/n$, $B = \sum X_i \preceq I$, $X_0 = I - B \succeq 0$, and
$$W = \frac{1}{(n)_6} \sum_{\text{distinct}} A_{i_1}\cdots A_{i_6} = \frac{n^6}{(n)_6} \sum_{\text{distinct}} X_{i_1}\cdots X_{i_6}.$$
Upper side is $I - W \succeq 0$ and lower side is $I + W \succeq 0$.

---

## PART 1. A uniform-in-$n$ rational NC-SOS architecture for $m = 6$

### 1.1 How each word orbit scales
Use the injective-sum basis: for a word pattern $\omega$ of length $\ell$ with $b$ distinct letters, $p_\omega = \sum$ over injective labelings of $\omega$. Call $r(\omega) = \ell - b$ the number of repeats.
At $X_i = I/n$, $p_\omega = (n)_b n^{-\ell} I = O(n^{-r})$. Any word containing $X_0$ vanishes there.

Rescale to $q_\omega = n^{r(\omega)} p_\omega$ and set $t = 1/n$. Then
$$q_\omega \cdot q_{\omega'} = \sum_{\text{merges }\mu} t^{k(\mu)} q_{(\omega \cdot \omega'/\mu)}, \quad k(\mu) \ge 0.$$
Target is $W = c(t)^{-1} q_{abcdef}$ with $c(t) = \prod_{j=1}^5 (1 - jt)$. Multiplying by $c(t)$, every equation of the $S_n$-reduced SDP has coefficients in $\mathbb{Z}[t]$ (up to Specht-projector normalizations rational in $n$).

### 1.2 The exact $1/n$ expansion, and when it is actually small
Exact Möbius formula:
$$\sum_{\text{distinct}} X_{i_1}\cdots X_{i_6} = \sum_{\pi \in \Pi_6} \mu(\hat 0, \pi) S_\pi, \quad \mu(\hat 0, \pi) = \prod_{\beta} (-1)^{|\beta|-1}(|\beta|-1)!.$$
The correct small parameter is $\delta = \max_i \|X_i\|$, not $1/n$. From $0 \preceq X_i \preceq \delta I$, repeated row/column Cauchy–Schwarz gives $\|S_\pi\| \le \delta^{6 - |\pi|}$, so
$$\left\|W - \frac{n^6}{(n)_6} B^6\right\| \le \frac{n^6}{(n)_6} \left(\prod_{j=1}^5 (1 + j\delta) - 1\right).$$
- **Lower side**: soft, perturbative at large $n$. At $\delta = 1/20$, $\prod(1+j\delta) - 1 = 0.993 < 1$, so for large $n$ lower side holds automatically unless some $X_i$ has norm $\gtrsim 1/20$. Extremals are "a few heavy matrices + light remainder".
- **Upper side**: rigid, nondegenerate local maximum at uniform point $X_i = (I + \varepsilon H_i)/n$, $\sum H_i = -Z$, $Z \succeq 0$:
  - Order 0: $W = I$
  - Order 1: $-(6/n) Z$
  - Order 2 ($Z = 0$): $-\frac{15}{n(n-1)} \sum H_i^2 = -\frac{15n}{n-1}\sum E_i^2 + O(E^3)$ (curvature $O(1)$ as $n \to \infty$; kernel is strictly the uniform-point moment vector, nothing extra from 2nd order!).
- **L6 vs L7**: Zhong's Lemma 3.2 writes $I \pm T_m(X) = F F^T$ with $\deg F \le \lceil m/2 \rceil = 3$ (morally degree-6 SOS for $n \ge 18$). Plan A: one uniform L7 cert on $[n_0, \infty)$; Plan B: uniform L6 cert for $n \ge N_0$ + separate exact L7 certs for $n = n_0 \dots N_0 - 1$.

### 1.3 Rational interpolation, exact rounding, and compact Lean
Don't interpolate floating solutions across $n$; solve **one parametric SDP** instead:
- Step 0: exact symbolic orbit tables in $s = n - n_0$ / $t = 1/(n_0 + s)$.
- Step 1: $S_n$ isotypic blocks + reversal/adjoint symmetry + separate signs/localizers.
- Step 2: Facial reduction (upper side only) on the trivial block kernel vector $G = N(s) \hat G N(s)^T$.
- Step 3: One parametric SDP per sign: $\hat G(t) = \sum_{d=0}^D \hat G_d t^d$ with **matrix Lukács form** on $t \in [0, 1/n_0]$:
  $$\hat G(t) = F_0(t)^T F_0(t) + t(1/n_0 - t) F_1(t)^T F_1(t).$$
  Turns "PSD for all $n \ge n_0$" into TWO constant PSD Gram matrices!
- Step 4: Peyrl–Parrilo rounding to $2^{-p}$, exact sparse linear correction, exact constant-matrix $LDL^T$ check (removes rational-function pivots entirely!).
- Step 5: Keep denominators small (scaled $q$-basis, one common denominator per block, fraction-free Bareiss, named projector factors).
- Step 6: Lean with only standard 3 axioms (`propext`, `Classical.choice`, `Quot.sound`): store certificates as `Int` arrays, prove polynomial/constant-$LDL^T$ checker sound once, discharge with kernel `decide` (NO `native_decide`!), prove orbit-level identity once so Lean never expands 6-index sums.

---

## PART 2. Pure-$\mathbb{Q}$ counterexamples for `weak-variance-conj` at `(7, 7)` and `(8, 9)`

### 2.1 Removing $\sqrt{2}$
- Case (a): $\sqrt{2}$ only in unit-vector normalization -> $P_v = v v^T / (v^T v)$ is already rational! Near-isosceles Pythagorean triples: `(119, 120, 169)` ($\sim 3\times 10^{-3}$), `(696, 697, 985)` ($\sim 5.1\times 10^{-4}$), `(4059, 4060, 5741)` ($\sim 8.7\times 10^{-5}$).
- Case (b): $\sqrt{2}$ as scalar weight -> Pell convergents: `99/70` ($7.2\times 10^{-5}$), `577/408` ($2.1\times 10^{-6}$), `1393/985` ($3.6\times 10^{-7}$).
- Case (c): $\sqrt{2}$ inside vector entries -> replace $(1, \sqrt{2})$ by $(408, 577)$.

### 2.2 Accuracy bounds preserving strict violation
With margins $\mu = 0.022419$ at $(7,7)$ and $\mu = 0.006246$ at $(8,9)$:
- `(7, 7)`, $\ell = 14$: $\eta < 0.0224 / 42 \approx 5.3 \times 10^{-4}$
- `(8, 9)`, $\ell = 16$: $\eta < 0.00625 / 48 \approx 1.3 \times 10^{-4}$
`577/408` or `1393/985` (or `(4059, 4060, 5741)`) is safe for both! After rationalizing, recompute $R$ exactly in $\mathbb{Q}$ and cite the exact rational value.

### 2.3 Getting Lean proof under 100 lines
Exploit symmetry / type sequences (avoid expanding $9! = 362880$ tuples): with 2 matrix types, at most $2^8 = 256$ sequences weighted by falling factorials. Certify with: (1) rational test vector $x$ with $x^T N x > (1+\mu') M x^T x$, (2) $LDL^T$ proof $M I - D \succeq 0$, (3) Mathlib bridge lemma $0 \preceq D \preceq M I \implies \|D\|_{L2} \le M$.

---

## PART 3. Unified paper architecture

### 3.1 Title and categories
- **Title**: *Exact thresholds and formally verified certificates for the Recht–Ré noncommutative AM–GM inequality: products of four, five and six matrices*
- **Categories**: `math.FA` primary; cross-list `math.OA`, `math.OC`, `cs.LG`. MSC: `15A45, 47A63, 90C22, 68V20`.

### 3.2 Priority and credit table
| Result | Prior work | What prior work covers | Our contribution | Wording |
|---|---|---|---|---|
| $m \le 3$, all $n$ | Lai–Lim `2006.01510`; Israel–Krahmer–Ward `1411.0333` ($m=3$); Zhang 2018 | Proved | None | Background |
| $m = 4$ | Zhong `2610.04874` Thm 3.5 ($n\sin^2(\pi/8)\ge 1 \Rightarrow n\ge 7$) & Thm 1.2 ($n\ge 8$); Lai–Lim numerical SDP $n=4,5$; Eriksson repo (`lluiseriksson/recht-re-m4-m5-lean4`, core Lean, no Mathlib) | $n\ge 7$ proved; $n=4,5,6$ claimed by Eriksson | Independent proof for all $n\ge 4$ with one rational-in-$n$ certificate; first Mathlib `L2Operator` formalization | "independently", "first formalization against Mathlib's L2 operator norm" |
| $m = 5$ | Lai–Lim (fails at $n=5$); Zhong Thm 1.2 ($n\ge 18$; Thm 3.5 needs $n\ge 21$); Eriksson repo (claimed iff $n\ge 6$) | $n\ge 18$, and $n=5$ failure | Exact threshold $n\ge 6$ with exact Gaussian-integer witness, uniform certificate, Mathlib formalization | "independently of Eriksson's announced result" |
| $m = 6$ upper | Zhong Thm 1.2 ($n\ge 18$; Thm 3.5 needs $n\ge 30$); Eriksson upper-threshold repo citing `ARR-2026-361KBXV4HJ99VSD5` (claims fails $n=6$, holds $n\ge 7$) | $n\ge 18$ proved; $n\ge 7$ claimed | Mathlib-verified certificate for $n\ge 7$; independent check of `81/80` | Credit Eriksson for the claim |
| $m = 6$ lower | Zhong Thm 1.2 ($n\ge 18$); Thm 1.1 / Lemma 2.3 ($W \succeq -(11/12)I$ for $n\ge 144$) | $n\ge 18$ | Failures at $n=6,7$ (`176/125`, `235/216`); certified for $n\ge 8$ | "to our knowledge, new" + search date |
| Symmetrized inequality | De Sa (NeurIPS 2020), failure at `(10, 10)` | `(10, 10)` | `(7, 7)`, `(8, 9)` in exact $\mathbb{Q}$ | "to our knowledge, the smallest known" |
| Related (different!) | Liu `2611.07649` (expected-norm AM–GM: $m=6$ fails $n\ge 11$ at $\rho=1/2$) | Different inequality | None | Explicitly distinguish |
| Related | Zhao `2612.13728` (block-of-4 $2\times 2$ rank-1, factor $1+\sqrt{2}$) | Closes block-of-4 route | None | Cite cleanly |

### 3.3 Polish checklist from `duet-smoke-01`
- Pin toolchain (`v4.36.0`), Mathlib commit (`lake-manifest`), exact 3 axioms (`propext`, `Classical.choice`, `Quot.sound`), ancillary exact-check script.
- Notation hygiene: rename matrix $s \to S/\Gamma$ (reserve $s = n - n_0$), word $w \to \omega$, intersection size $j \to \iota$; explain `(N-2, 2)` isotypic block once; never call SOS a Frobenius bound; cite Zhong Thm 3.5 & Thm 1.2 explicitly; note $A_i \preceq P$ uses $A_j \succeq 0$; explain word-pattern splits and 4-cycle adjacency; drop unused arg of `\pivot`; add "reduces to" column; avoid "world-first" in paper text (use "to our knowledge" + date).
