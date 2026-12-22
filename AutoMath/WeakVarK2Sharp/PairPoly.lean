module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Polynomials of the model on ordered pairs

The coefficients that occur in `AutoMath.WeakVarK2Sharp.PairModel`, as polynomials over a
commutative ring. They are evaluated over `ℤ` and used over `ℝ`; `good_cast` connects the two.
-/

@[expose] public section

namespace AutoMath.WeakVarK2Sharp

/-! ### Data and polynomials -/

/-- The data of the model: the number `n` of matrices and eleven coefficients. -/
structure Par (K : Type*) where
  /-- the number of matrices -/
  n : K
  /-- the coefficient of the first unit vector in `g_a` -/
  D : K
  /-- the coefficient of `[i = a]` in `g_a` -/
  h0 : K
  /-- the coefficient of `[j = a]` in `g_a` -/
  h1 : K
  /-- the constant in `g_a` -/
  h2 : K
  /-- the coefficient of `[i = a] [j = c]` in `w_ac` -/
  e1 : K
  /-- the coefficient of `[i = c] [j = a]` in `w_ac` -/
  e2 : K
  /-- the coefficient of `[i = a]` in `w_ac` -/
  e3 : K
  /-- the coefficient of `[j = a]` in `w_ac` -/
  e4 : K
  /-- the coefficient of `[i = c]` in `w_ac` -/
  e5 : K
  /-- the coefficient of `[j = c]` in `w_ac` -/
  e6 : K
  /-- the constant in `w_ac` -/
  e7 : K

/-- The coefficients of an invariant quadratic form in `f` and the table `X`. Below, `R` and `C`
are the row and column sums of `X`, and `S` is the sum of all entries. -/
structure Form (K : Type*) where
  /-- the coefficient of `f ^ 2` -/
  ff : K
  /-- the coefficient of `f * S` -/
  fs : K
  /-- the coefficient of `S ^ 2` -/
  ss : K
  /-- the coefficient of `∑ i, R i ^ 2` -/
  rr : K
  /-- the coefficient of `∑ i, R i * C i` -/
  rc : K
  /-- the coefficient of `∑ i, C i ^ 2` -/
  cc : K
  /-- the coefficient of `∑ i j, X i j ^ 2` -/
  nn : K
  /-- the coefficient of `∑ i j, X i j * X j i` -/
  mm : K

section Polynomials

variable {K : Type*} [CommRing K]

/-- The squared norm. -/
def Form.one : Form K := ⟨1, 0, 0, 0, 0, 0, 1, 0⟩

/-- `∑ i, (u₀ δ i + u₁ y i + u₂) (v₀ δ i + v₁ y i + v₂)` if `δ` is the indicator of one index, `y`
vanishes at that index, `∑ y = s` and `∑ y ^ 2 = q`. -/
def lq (n q s : K) (u v : K × K × K) : K :=
  u.1 * v.1 + u.1 * v.2.2 + u.2.2 * v.1 + u.2.1 * v.2.1 * q +
    (u.2.1 * v.2.2 + u.2.2 * v.2.1) * s + n * (u.2.2 * v.2.2)

/-- The sum over `i` of `lq`, where the arguments of `lq` are linear in `δ i` and `y i`. -/
def lq2 (n q s : K) (a b c a' b' c' : K × K × K) : K :=
  lq n q s a a' + lq n q s a c' + lq n q s c a' + lq n q s b b' * q +
    (lq n q s b c' + lq n q s c b') * s + n * lq n q s c c'

variable (p : Par K) (k : Form K)

/-- The row sums of `x g_a + ∑ c, y c w_ac`. -/
def rowT (x s : K) : K × K × K :=
  (p.e1 * s + p.n * (x * p.h0 + s * p.e3) - (x * p.h0 + s * p.e3 + (x * p.h1 + s * p.e4)),
    p.e2 + p.n * p.e5 - (p.e5 + p.e6),
    x * p.h1 + s * p.e4 + p.n * (x * p.h2 + s * p.e7) + p.e6 * s - (x * p.h2 + s * p.e7))

/-- The column sums of `x g_a + ∑ c, y c w_ac`. -/
def colT (x s : K) : K × K × K :=
  (p.e2 * s + p.n * (x * p.h1 + s * p.e4) - (x * p.h0 + s * p.e3 + (x * p.h1 + s * p.e4)),
    p.e1 + p.n * p.e6 - (p.e5 + p.e6),
    x * p.h0 + s * p.e3 + p.n * (x * p.h2 + s * p.e7) + p.e5 * s - (x * p.h2 + s * p.e7))

/-- The diagonal entries that are removed from `x g_a + ∑ c, y c w_ac`. -/
def diagT (x s : K) : K × K × K :=
  (x * p.h0 + s * p.e3 + (x * p.h1 + s * p.e4), p.e5 + p.e6, x * p.h2 + s * p.e7)

/-- The sum of the squared entries of `x g_a + ∑ c, y c w_ac`. -/
def sqT (x s q : K) : K :=
  lq2 p.n q s (0, p.e2, x * p.h1 + s * p.e4) (p.e1, 0, p.e6)
      (x * p.h0 + s * p.e3, p.e5, x * p.h2 + s * p.e7)
      (0, p.e2, x * p.h1 + s * p.e4) (p.e1, 0, p.e6)
      (x * p.h0 + s * p.e3, p.e5, x * p.h2 + s * p.e7) -
    lq p.n q s (diagT p x s) (diagT p x s)

/-- The sum of the products of opposite entries of `x g_a + ∑ c, y c w_ac`. -/
def opT (x s q : K) : K :=
  lq2 p.n q s (0, p.e2, x * p.h1 + s * p.e4) (p.e1, 0, p.e6)
      (x * p.h0 + s * p.e3, p.e5, x * p.h2 + s * p.e7)
      (0, p.e1, x * p.h0 + s * p.e3) (p.e2, 0, p.e5)
      (x * p.h1 + s * p.e4, p.e6, x * p.h2 + s * p.e7) -
    lq p.n q s (diagT p x s) (diagT p x s)

/-- The sum of all entries of `x g_a + ∑ c, y c w_ac`. -/
def totT (x s : K) : K :=
  (rowT p x s).1 + (rowT p x s).2.1 * s + p.n * (rowT p x s).2.2

/-- The value of the form `k` on `x g_a + ∑ c, y c w_ac`, where `s = ∑ y` and `q = ∑ y ^ 2`. -/
def loc (x s q : K) : K :=
  k.ff * (p.D * x) ^ 2 + k.fs * (p.D * x * totT p x s) + k.ss * totT p x s ^ 2 +
    k.rr * lq p.n q s (rowT p x s) (rowT p x s) + k.rc * lq p.n q s (rowT p x s) (colT p x s) +
    k.cc * lq p.n q s (colT p x s) (colT p x s) + k.nn * sqT p x s q + k.mm * opT p x s q

/-- The coefficient of `x ^ 2` in `loc`. -/
def cxx : K := loc p k 1 0 0
/-- The coefficient of `s ^ 2` in `loc`. -/
def css : K := loc p k 0 1 0
/-- The coefficient of `q` in `loc`. -/
def cqq : K := loc p k 0 0 1
/-- The coefficient of `x * s` in `loc`. -/
def cxs : K := loc p k 1 1 0 - loc p k 1 0 0 - loc p k 0 1 0

/-- The coefficients of `⟨w_ac, X⟩` summed over `c`. -/
def sig : K × K × K :=
  (p.e1 + (p.n - 1) * p.e3 - p.e5, p.e2 + (p.n - 1) * p.e4 - p.e6, p.e5 + p.e6 + (p.n - 1) * p.e7)

/-- The coefficients of the sum of the products of two linear forms in `R i`, `C i`, `S`. -/
def tot (F : (K × K × K) → (K × K × K) → K) : K :=
  cxx p k * F (p.h0, p.h1, p.h2) (p.h0, p.h1, p.h2) + cxs p k * F (p.h0, p.h1, p.h2) (sig p) +
    css p k * F (sig p) (sig p) +
    cqq p k * (2 * p.e1 * (F (p.e3, p.e4, p.e7) (1, 0, 0) + F (p.e5, p.e6, 0) (0, 1, 0)) +
      2 * p.e2 * (F (p.e3, p.e4, p.e7) (0, 1, 0) + F (p.e5, p.e6, 0) (1, 0, 0)) +
      p.n * F (p.e3, p.e4, p.e7) (p.e3, p.e4, p.e7) + p.n * F (p.e5, p.e6, 0) (p.e5, p.e6, 0) -
      F (p.e3 + p.e5, p.e4 + p.e6, p.e7) (p.e3 + p.e5, p.e4 + p.e6, p.e7))

/-- The coefficients of the form `v ↦ ∑ a, k (B a v)`. -/
def step : Form K where
  ff := p.n * p.D ^ 2 * cxx p k
  fs := p.D * (2 * cxx p k * (p.h0 + p.h1 + p.n * p.h2) +
    cxs p k * ((sig p).1 + (sig p).2.1 + p.n * (sig p).2.2))
  ss := tot p k (fun u v => (u.1 + u.2.1) * v.2.2 + u.2.2 * (v.1 + v.2.1) + p.n * u.2.2 * v.2.2) +
    2 * cqq p k * (p.e3 + p.e4 + p.n * p.e7) * (p.e5 + p.e6)
  rr := tot p k fun u v => u.1 * v.1
  rc := tot p k fun u v => u.1 * v.2.1 + u.2.1 * v.1
  cc := tot p k fun u v => u.2.1 * v.2.1
  nn := cqq p k * (p.e1 ^ 2 + p.e2 ^ 2)
  mm := 2 * cqq p k * p.e1 * p.e2

/-- The coefficient of `∑ (R i - S / n) ^ 2` in `μ - k`, scaled. -/
def d11 (μ : K) : K :=
  p.n * (p.n - 1) * (μ - k.nn - k.mm) + (p.n - 1) * (p.n - 2) * (μ - k.nn + k.mm) -
    2 * p.n * (p.n - 1) * (p.n - 2) * k.rr
/-- The coefficient of `∑ (R i - S / n) (C i - S / n)` in `μ - k`, scaled. -/
def d12 (μ : K) : K :=
  2 * p.n * (p.n - 1) * (μ - k.nn - k.mm) - 2 * (p.n - 1) * (p.n - 2) * (μ - k.nn + k.mm) -
    2 * p.n * (p.n - 1) * (p.n - 2) * k.rc
/-- The coefficient of `∑ (C i - S / n) ^ 2` in `μ - k`, scaled. -/
def d22 (μ : K) : K :=
  p.n * (p.n - 1) * (μ - k.nn - k.mm) + (p.n - 1) * (p.n - 2) * (μ - k.nn + k.mm) -
    2 * p.n * (p.n - 1) * (p.n - 2) * k.cc
/-- The coefficient of `f ^ 2` in `μ - k`, scaled. -/
def dff (μ : K) : K := 2 * p.n * (p.n - 1) * (p.n - 2) * (μ - k.ff)
/-- The coefficient of `f * S` in `μ - k`, scaled. -/
def dfs : K := -(2 * p.n * (p.n - 1) * (p.n - 2) * k.fs)
/-- The coefficient of `S ^ 2` in `μ - k`, scaled. -/
def dss (μ : K) : K :=
  p.n * (-(2 * p.n * (μ - k.nn - k.mm)) - 2 * p.n * (p.n - 1) * (p.n - 2) * k.ss) +
    d11 p k μ + d12 p k μ + d22 p k μ

/-- The scalar product of `g_a` with the vector `(f; u, v, z)`, whose table is `u` in row `a`, `v`
in column `a` and `z` elsewhere. -/
def moveX (f u v z : K) : K :=
  p.D * f + (p.n - 1) * ((p.h0 + p.h2) * u + (p.h1 + p.h2) * v) + (p.n - 1) * (p.n - 2) * p.h2 * z

/-- The scalar product of `w_ac` with the vector `(f; u, v, z)`. -/
def moveY (u v z : K) : K :=
  (p.e1 + p.e6 + (p.n - 1) * (p.e3 + p.e7)) * u + (p.e2 + p.e5 + (p.n - 1) * (p.e4 + p.e7)) * v +
    (p.n - 2) * (p.e5 + p.e6 + (p.n - 1) * p.e7) * z

/-- The image of `(f; u, v, z)` under `B a`. -/
def move (t : K × K × K × K) : K × K × K × K :=
  let x := moveX p t.1 t.2.1 t.2.2.1 t.2.2.2
  let y := moveY p t.2.1 t.2.2.1 t.2.2.2
  (p.D * x, (p.h0 + p.h2) * x + (p.e1 + p.e6 + (p.n - 1) * (p.e3 + p.e7)) * y,
    (p.h1 + p.h2) * x + (p.e2 + p.e5 + (p.n - 1) * (p.e4 + p.e7)) * y,
    p.h2 * x + (p.e5 + p.e6 + (p.n - 1) * p.e7) * y)

/-- The squared norm of `(f; u, v, z)`. -/
def sqNorm (t : K × K × K × K) : K :=
  t.1 ^ 2 + (p.n - 1) * (t.2.1 ^ 2 + t.2.2.1 ^ 2) + (p.n - 1) * (p.n - 2) * t.2.2.2 ^ 2

/-- The value of `k` on the vector `(f; r, r, r)`. -/
def val (f r : K) : K :=
  k.ff * f ^ 2 + k.fs * (f * (p.n * (p.n - 1) * r)) + k.ss * (p.n * (p.n - 1) * r) ^ 2 +
    p.n * ((p.n - 1) * r) ^ 2 * (k.rr + k.rc + k.cc) + p.n * (p.n - 1) * r ^ 2 * (k.nn + k.mm)

/-- The amount by which the inequality is violated by the vector `(f; r, r, r)`, scaled. -/
def excess (μ f r : K) : K :=
  p.n * (val p k f r - p.n * sqNorm p (move p (move p (f, r, r, r)))) -
    (p.n - 1) * (μ * (f ^ 2 + p.n * (p.n - 1) * r ^ 2))

/-- The inequalities that imply `k ≤ μ` and a positive excess. -/
def GoodForm [LT K] (μ f r : K) : Prop :=
  0 < μ - k.nn - k.mm ∧ 0 < μ - k.nn + k.mm ∧ 0 < d11 p k μ ∧
    0 < 4 * d11 p k μ * d22 p k μ - d12 p k μ ^ 2 ∧ 0 < dff p k μ ∧
    0 < 4 * dff p k μ * dss p k μ - p.n * dfs p k ^ 2 ∧ 0 < excess p k μ f r

/-- The inequalities for the form of `∑ a b, B b * B a * B a * B b`. -/
def Good [LT K] (μ f r : K) : Prop := GoodForm p (step p (step p Form.one)) μ f r

end Polynomials

/-! ### From `ℤ` to `ℝ` -/

section Cast

/-- The data, read as real numbers. -/
def Par.toReal (p : Par ℤ) : Par ℝ :=
  ⟨p.n, p.D, p.h0, p.h1, p.h2, p.e1, p.e2, p.e3, p.e4, p.e5, p.e6, p.e7⟩

/-- The coefficients, read as real numbers. -/
def Form.toReal (k : Form ℤ) : Form ℝ := ⟨k.ff, k.fs, k.ss, k.rr, k.rc, k.cc, k.nn, k.mm⟩

variable (p : Par ℤ) (k : Form ℤ)

theorem one_cast : (Form.one : Form ℤ).toReal = Form.one := by
  simp [Form.toReal, Form.one]

theorem loc_cast (x s q : ℤ) :
    loc p.toReal k.toReal (x : ℝ) s q = ((loc p k x s q : ℤ) : ℝ) := by
  simp only [loc, totT, rowT, colT, sqT, opT, diagT, lq2, lq, Par.toReal, Form.toReal]
  push_cast
  ring

theorem cxx_cast : cxx p.toReal k.toReal = ((cxx p k : ℤ) : ℝ) := by
  simpa [cxx] using loc_cast p k 1 0 0

theorem css_cast : css p.toReal k.toReal = ((css p k : ℤ) : ℝ) := by
  simpa [css] using loc_cast p k 0 1 0

theorem cqq_cast : cqq p.toReal k.toReal = ((cqq p k : ℤ) : ℝ) := by
  simpa [cqq] using loc_cast p k 0 0 1

theorem cxs_cast : cxs p.toReal k.toReal = ((cxs p k : ℤ) : ℝ) := by
  have h1 := loc_cast p k 1 1 0
  have h2 := loc_cast p k 1 0 0
  have h3 := loc_cast p k 0 1 0
  push_cast at h1 h2 h3
  rw [cxs, cxs, h1, h2, h3]
  push_cast
  ring

theorem step_cast : step p.toReal k.toReal = (step p k).toReal := by
  simp only [step, tot, sig, cxx_cast, css_cast, cqq_cast, cxs_cast]
  simp only [Par.toReal, Form.toReal]
  congr 1 <;> push_cast <;> ring

theorem goodForm_cast {μ f r : ℤ} (h : GoodForm p k μ f r) :
    GoodForm p.toReal k.toReal (μ : ℝ) f r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Form.toReal] using (Int.cast_pos (R := ℝ)).mpr h1
  · simpa [Form.toReal] using (Int.cast_pos (R := ℝ)).mpr h2
  · simpa [d11, Form.toReal, Par.toReal] using (Int.cast_pos (R := ℝ)).mpr h3
  · simpa [d11, d12, d22, Form.toReal, Par.toReal] using (Int.cast_pos (R := ℝ)).mpr h4
  · simpa [dff, Form.toReal, Par.toReal] using (Int.cast_pos (R := ℝ)).mpr h5
  · simpa [dff, dfs, dss, d11, d12, d22, Form.toReal, Par.toReal] using
      (Int.cast_pos (R := ℝ)).mpr h6
  · simpa [excess, val, sqNorm, move, moveX, moveY, Form.toReal, Par.toReal] using
      (Int.cast_pos (R := ℝ)).mpr h7

theorem good_cast {μ f r : ℤ} (h : Good p μ f r) : Good p.toReal (μ : ℝ) f r := by
  have h1 := goodForm_cast p _ h
  rwa [← step_cast, ← step_cast, one_cast] at h1

instance (μ f r : ℤ) : Decidable (Good p μ f r) := by
  unfold Good GoodForm
  infer_instance

end Cast

end AutoMath.WeakVarK2Sharp
