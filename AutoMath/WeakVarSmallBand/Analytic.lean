module

public import AutoMath.WeakVarSmallBand.Invariant

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The rows `n ≥ 221`

Put `ρ = 1 / (n - 1)`, `r = 1 - √2 ρ` and `L = (√2 + 1) α + C`. Then
`L' = r L + √2 (√2 + 1) ρ α` and `α_j ≤ (√2 / 2) ^ j`, which gives
`L_k ≤ (√2 + 1) r ^ k / (1 - 2 (√2 + 1) ρ)`. Together with `α ≥ -3 ρ C` this bounds `C_k`, and
`√2 ρ k ≥ (5 √2 / 12) (1 + 23 ρ)` for `12 k ≥ 5 n + 110` makes the quadratic form `q(α_k, C_k)`
smaller than `q(1, 0)`.
-/

@[expose] public section

namespace AutoMath.WeakVarSmallBand

theorem sqrt_two_gt : (1.4142 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)

theorem sqrt_two_lt : √2 < (1.4143 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Signs and sizes of `α` and `C`. -/
theorem state_bounds {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 220) (k : ℕ) :
    0 ≤ (state ρ k).2.1 ∧ -(3 * ρ * (state ρ k).2.1) ≤ (state ρ k).1 ∧
      (state ρ k).1 ≤ (√2 / 2) ^ k := by
  have hw1 := sqrt_two_gt
  have hw2 := sqrt_two_lt
  induction k with
  | zero => simp [state]
  | succ k ih =>
    obtain ⟨hc, ha, hb⟩ := ih
    simp only [state, div_sqrt_two]
    generalize (state ρ k).1 = a at *
    generalize (state ρ k).2.1 = c at *
    generalize √2 = w at *
    have hρc : 0 ≤ ρ * c := mul_nonneg h0.le hc
    have h3 : -(4 * (ρ * c)) ≤ a - ρ * c := by linarith
    have h4 : -(2 * w * (ρ * c)) ≤ w / 2 * (a - ρ * c) := by nlinarith
    have h5 : ρ * (ρ * c) ≤ 1 / 220 * (ρ * c) := mul_le_mul_of_nonneg_right h1 hρc
    have h6 : ρ * c ≤ 1 / 220 * c := mul_le_mul_of_nonneg_right h1 hc
    have h7 : w * (ρ * c) ≤ 1.4143 * (ρ * c) := mul_le_mul_of_nonneg_right hw2.le hρc
    refine ⟨by linarith, ?_, ?_⟩
    · have h8 : -(3 * ρ * (w / 2 * (a - ρ * c))) ≤ 3 * ρ * (2 * w * (ρ * c)) := by
        have := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 3 * ρ)
        linarith
      have h9 : ρ * (w * (ρ * c)) ≤ 1 / 220 * (1.4143 * (ρ * c)) :=
        mul_le_mul h1 h7 (by positivity) (by norm_num)
      nlinarith
    · rw [pow_succ]
      have : a - ρ * c ≤ (w / 2) ^ k := by linarith
      have h8 := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ w / 2)
      linarith

/-- The bound for `L = (√2 + 1) α + C`. -/
theorem linear_bound {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 220) (k : ℕ) :
    (1 - 2 * (√2 + 1) * ρ) * ((√2 + 1) * (state ρ k).1 + (state ρ k).2.1) ≤
      (√2 + 1) * ((1 - √2 * ρ) ^ k - 2 * (√2 + 1) * ρ * (√2 / 2) ^ k) := by
  have hw1 := sqrt_two_gt
  have hw2 := sqrt_two_lt
  have h2 := sq_sqrt_two
  induction k with
  | zero =>
    simp only [state, pow_zero]
    linarith
  | succ k ih =>
    have hb := (state_bounds h0 h1 k).2.2
    simp only [state, div_sqrt_two, pow_succ]
    generalize (state ρ k).1 = a at *
    generalize (state ρ k).2.1 = c at *
    generalize √2 = w at *
    generalize (w / 2) ^ k = s at *
    generalize (1 - w * ρ) ^ k = r at *
    have hr : 0 ≤ 1 - w * ρ := by nlinarith
    have hm : 0 ≤ 1 - 2 * (w + 1) * ρ := by nlinarith
    have e : (w + 1) * (w / 2 * (a - ρ * c)) + (c + w / 2 * (a - ρ * c) + ρ * c) =
        (1 - w * ρ) * ((w + 1) * a + c) + w * (w + 1) * ρ * a := by
      linear_combination (1 / 2 * (a - ρ * c)) * h2
    rw [e]
    have h3 := mul_le_mul_of_nonneg_left ih hr
    have h4 := mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ (1 - 2 * (w + 1) * ρ) * (w * (w + 1) * ρ))
    have e2 : (w + 1) * (r * (1 - w * ρ) - 2 * (w + 1) * ρ * (s * (w / 2))) =
        (1 - w * ρ) * ((w + 1) * (r - 2 * (w + 1) * ρ * s)) +
          (1 - 2 * (w + 1) * ρ) * (w * (w + 1) * ρ) * s := by
      linear_combination (-(w + 1) * ρ * s) * h2
    rw [e2]
    linarith

/-- The bound for `C`. -/
theorem state_C_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 220) {k : ℕ}
    (hk : 5 / 12 * (1 + 23 * ρ) ≤ ρ * k) : (state ρ k).2.1 ≤ 1.3437 := by
  have hw1 := sqrt_two_gt
  have hw2 := sqrt_two_lt
  obtain ⟨hc, ha, -⟩ := state_bounds h0 h1 k
  have hL := linear_bound h0 h1 k
  have h3 : (1 - √2 * ρ) ^ k * (1.7968 * (1 + 13.5 * ρ)) ≤ 1 := by
    have h4 : (1 - √2 * ρ) ^ k ≤ Real.exp (-(√2 * ρ * k)) := by
      have h5 : 1 - √2 * ρ ≤ Real.exp (-(√2 * ρ)) := by
        linarith [Real.add_one_le_exp (-(√2 * ρ))]
      calc _ ≤ Real.exp (-(√2 * ρ)) ^ k := by
            gcongr
            nlinarith
        _ = _ := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
    have h6 : 1.7968 * (1 + 13.5 * ρ) ≤ Real.exp (√2 * ρ * k) := by
      have h7 : (0.58925 : ℝ) + 13.5 * ρ ≤ √2 * ρ * k := by
        have : 1.4142 * (5 / 12 * (1 + 23 * ρ)) ≤ √2 * (ρ * k) :=
          mul_le_mul hw1.le hk (by positivity) (by positivity)
        linarith
      have h8 : (1.7968 : ℝ) ≤ Real.exp 0.58925 := by
        refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 4)
        norm_num [Finset.sum_range_succ, Nat.factorial]
      refine le_trans ?_ (Real.exp_le_exp.mpr h7)
      rw [Real.exp_add]
      exact mul_le_mul h8 (by linarith [Real.add_one_le_exp (13.5 * ρ)]) (by positivity)
        (Real.exp_pos _).le
    calc _ ≤ Real.exp (-(√2 * ρ * k)) * Real.exp (√2 * ρ * k) := by gcongr
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hs : 0 ≤ (√2 / 2) ^ k := by positivity
  generalize (state ρ k).1 = a at *
  generalize (state ρ k).2.1 = c at *
  generalize √2 = w at *
  generalize (w / 2) ^ k = s at *
  generalize (1 - w * ρ) ^ k = r at *
  have hρc : 0 ≤ ρ * c := mul_nonneg h0.le hc
  have hm : 0 ≤ 1 - 2 * (w + 1) * ρ := by nlinarith
  have h4 : (1 - 2 * (w + 1) * ρ) * ((1 - 3 * (w + 1) * ρ) * c) ≤ (w + 1) * r := by
    have h5 : (1 - 3 * (w + 1) * ρ) * c ≤ (w + 1) * a + c := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 hm
    have h7 : 0 ≤ (w + 1) * (2 * (w + 1) * ρ * s) := by positivity
    linarith
  have h5 : (1 - 12.1 * ρ) * c ≤ 2.4143 * r := by
    have h6 : (1 - 12.1 * ρ) * c ≤ (1 - 2 * (w + 1) * ρ) * ((1 - 3 * (w + 1) * ρ) * c) := by
      have : 5 * (w + 1) * (ρ * c) ≤ 12.1 * (ρ * c) := by gcongr; linarith
      have h8 : 0 ≤ 6 * (w + 1) ^ 2 * (ρ * (ρ * c)) := by positivity
      nlinarith
    rcases le_or_gt 0 r with h | h
    · nlinarith
    · have h9 : 0 ≤ (1 - 12.1 * ρ) * c := mul_nonneg (by linarith) hc
      nlinarith
  have h6 : (1 - 12.1 * ρ) * c * (1.7968 * (1 + 13.5 * ρ)) ≤ 2.4143 := by
    have := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 1.7968 * (1 + 13.5 * ρ))
    linarith
  have h7 : (1 : ℝ) ≤ (1 - 12.1 * ρ) * (1 + 13.5 * ρ) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h7 hc]

/-- The value for distinct letters exceeds `1` for all `n ≥ 221` and `12 k ≥ 5 n + 110`. -/
theorem one_lt_of_large {n k : ℕ} (hn : 221 ≤ n) (hk : 5 * n + 110 ≤ 12 * k) :
    1 < (state (1 / ((n : ℝ) - 1)) k).2.2 := by
  have hw1 := sqrt_two_gt
  have hw2 := sqrt_two_lt
  have hn' : (221 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : 5 * (n : ℝ) + 110 ≤ 12 * k := by exact_mod_cast hk
  have hp : (0 : ℝ) < n - 1 := by linarith
  have h0 : 0 < 1 / ((n : ℝ) - 1) := by positivity
  have h1 : 1 / ((n : ℝ) - 1) ≤ 1 / 220 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : 5 / 12 * (1 + 23 * (1 / ((n : ℝ) - 1))) ≤ 1 / ((n : ℝ) - 1) * k := by
    rw [← sub_nonneg]
    have : 1 / ((n : ℝ) - 1) * k - 5 / 12 * (1 + 23 * (1 / ((n : ℝ) - 1))) =
        (12 * k - (5 * n + 110)) / (12 * (n - 1)) := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (by linarith) (by linarith)
  generalize 1 / ((n : ℝ) - 1) = ρ at *
  refine one_lt_of_q_lt h0 (by linarith) ?_
  obtain ⟨hc, ha, hb⟩ := state_bounds h0 h1 k
  have hC := state_C_le h0 h1 h2
  have hs : (√2 / 2) ^ k ≤ 1 / 1000 := by
    calc (√2 / 2) ^ k ≤ (√2 / 2) ^ 20 :=
          pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
      _ = (√2 ^ 2) ^ 10 / 2 ^ 20 := by ring
      _ ≤ _ := by rw [sq_sqrt_two]; norm_num
  have hb' := hb.trans hs
  simp only [q]
  generalize (state ρ k).1 = a at *
  generalize (state ρ k).2.1 = c at *
  generalize √2 = w at *
  have h3 : (w + 1 - ρ) * c ^ 2 ≤ 2.4143 * 1.3437 ^ 2 := by gcongr; linarith
  have h4 : (ρ + w + 3) * a ^ 2 + 2 * (1 + ρ) * a * c ≤ 0.01 := by
    rcases le_or_gt a 0 with h | h
    · have h5 : (ρ + w + 3) * -a ≤ 2 * (1 + ρ) * c := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h5 (neg_nonneg.mpr h)]
    · have h5 : (ρ + w + 3) * a ^ 2 ≤ 5 * (1 / 1000) ^ 2 := by gcongr; linarith
      have h6 : 2 * (1 + ρ) * a * c ≤ 2 * (1 + 1 / 220) * (1 / 1000) * 1.3437 := by gcongr
      linarith
  linarith

end AutoMath.WeakVarSmallBand
