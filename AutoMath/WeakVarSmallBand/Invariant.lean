module

public import AutoMath.WeakVarSmallBand.DeSaModel

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# A polynomial invariant of the recursion

With `q(a, c) = (ρ + √2 + 3) a² + 2 (1 + ρ) a c + (√2 + 1 - ρ) c²` and
`D = (√2 - 1 - ρ) (ρ + √2 + 2)`, the triple `(α, C, N) = state ρ k` satisfies
`D (N - 1) = ρ (q(1, 0) - q(α, C))`. So `N > 1` as soon as `q(α, C) < q(1, 0)`.
-/

@[expose] public section

namespace AutoMath.WeakVarSmallBand

/-- The quadratic form of the invariant. -/
noncomputable def q (ρ a c : ℝ) : ℝ :=
  (ρ + √2 + 3) * a ^ 2 + 2 * (1 + ρ) * a * c + (√2 + 1 - ρ) * c ^ 2

theorem sq_sqrt_two : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)

theorem div_sqrt_two (x : ℝ) : x / √2 = √2 / 2 * x := by
  have : √2 ≠ (0 : ℝ) := by positivity
  field_simp
  rw [sq_sqrt_two]

/-- The invariant. -/
theorem invariant (ρ : ℝ) (k : ℕ) :
    (√2 - 1 - ρ) * (ρ + √2 + 2) * ((state ρ k).2.2 - 1) =
      ρ * (q ρ 1 0 - q ρ (state ρ k).1 (state ρ k).2.1) := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    simp only [state, div_sqrt_two]
    simp only [q] at ih ⊢
    generalize (state ρ k).1 = a at *
    generalize (state ρ k).2.1 = c at *
    generalize (state ρ k).2.2 = N at *
    generalize hw : √2 = w at *
    have h2 : w ^ 2 = 2 := by rw [← hw, sq_sqrt_two]
    have key : ρ * ((ρ + w + 3) * a ^ 2 + 2 * (1 + ρ) * a * c + (w + 1 - ρ) * c ^ 2 -
        ((ρ + w + 3) * (w / 2 * (a - ρ * c)) ^ 2 +
          2 * (1 + ρ) * (w / 2 * (a - ρ * c)) * (c + w / 2 * (a - ρ * c) + ρ * c) +
          (w + 1 - ρ) * (c + w / 2 * (a - ρ * c) + ρ * c) ^ 2)) =
        (w - 1 - ρ) * (ρ + w + 2) * (-(2 * ρ * a * c)) := by
      linear_combination (-a ^ 2 * ρ ^ 2 / 2 - 3 * a ^ 2 * ρ / 2 + a * c * ρ ^ 3 +
        2 * a * c * ρ ^ 2 + a * c * ρ - c ^ 2 * ρ ^ 4 / 2 - c ^ 2 * ρ ^ 3 / 2 + c ^ 2 * ρ ^ 2 +
        w * (-a ^ 2 * ρ / 2 + a * c * ρ ^ 2 - c ^ 2 * ρ ^ 3 / 2)) * h2
    linear_combination ih - key

theorem one_lt_of_q_lt {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 3) {k : ℕ}
    (h : q ρ (state ρ k).1 (state ρ k).2.1 < q ρ 1 0) : 1 < (state ρ k).2.2 := by
  have h2 : (1.4 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 : 0 < (√2 - 1 - ρ) * (ρ + √2 + 2) := mul_pos (by linarith) (by linarith)
  have h4 := invariant ρ k
  have h5 : 0 < ρ * (q ρ 1 0 - q ρ (state ρ k).1 (state ρ k).2.1) := mul_pos h0 (by linarith)
  rw [← h4] at h5
  linarith [(mul_pos_iff_of_pos_left h3).mp h5]

end AutoMath.WeakVarSmallBand
