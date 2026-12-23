module

public import AutoMath.WeakVarAllK.Closed

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The ranges covered by the closed bound

These are `k ≥ 95` with `5 n > 12 k - 110`, `87 ≤ k ≤ 94` with `9 n > 22 k - 84`, and
`61 ≤ k ≤ 86` with `n ≥ 286`. For `k ≥ 95` the bound is a polynomial in `k - 95` with positive
coefficients.
-/

@[expose] public section

namespace AutoMath.WeakVarAllK

open AutoMath.WeakVarK2 (WeakVarHolds)

/-- Failure for `k ≥ 95`. -/
theorem not_holds_slope {k n d : ℕ} (hk : 95 ≤ k) (h : 12 * k < 5 * n + 110) (hd : 3 ≤ d) :
    ¬ WeakVarHolds n k d := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 94 + j + 1 := ⟨k - 95, by omega⟩
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 2 := ⟨n - 2, by omega⟩
  have h1 : 12 * (j : ℝ) + 1021 ≤ 5 * M := by exact_mod_cast (by omega : 12 * j + 1021 ≤ 5 * M)
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  refine not_holds_of_closed hd (M₀ := (12 * j + 1021) / 5) (by linarith) (by linarith) ?_ ?_ ?_
  · push_cast
    linarith
  · have : 12 * j + 1021 ≤ 5 * M := by omega
    nlinarith
  · rw [← sub_pos]
    push_cast
    have : 657 / 4177 * gainPoly (94 + (j : ℝ)) (57 / (500 * (94 + (j : ℝ) + 1)))
        (3 / 5 - 2 / 5 / ((12 * j + 1021) / 5)) (9 / 20 / ((12 * j + 1021) / 5))
          (13 / 10 / ((12 * (j : ℝ) + 1021) / 5) ^ 2) - 128 / 55 * (94 + (j : ℝ)) =
        (7025308884 * (j : ℝ) ^ 4 + 1873283829777 * (j : ℝ) ^ 3 + 167216513936367 * (j : ℝ) ^ 2 +
          5073348507830630 * j + 6788958579664112) / (1837880000 * (12 * j + 1021) ^ 2) := by
      rw [gainPoly]
      field_simp
      ring
    rw [this]
    positivity

/-- Failure for `87 ≤ k ≤ 94`. -/
theorem not_holds_middle_high {k n d : ℕ} (hk : 87 ≤ k) (hk' : k ≤ 94) (h : 22 * k < 9 * n + 84)
    (hd : 3 ≤ d) : ¬ WeakVarHolds n k d := by
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 2 := ⟨n - 2, by omega⟩
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have h1 : 22 * K ≤ 9 * M + 79 := by omega
  have h2 : 22 * (K : ℝ) ≤ 9 * M + 79 := by exact_mod_cast h1
  have h3 : (86 : ℝ) ≤ K := by exact_mod_cast (by omega : 86 ≤ K)
  have h4 : (K : ℝ) ≤ 93 := by exact_mod_cast (by omega : K ≤ 93)
  refine not_holds_of_closed hd (M₀ := (22 * K - 79) / 9) (by linarith) (by linarith)
    (by linarith) (by nlinarith) ?_
  clear h h1 h2 h3 h4
  obtain ⟨hk, hk'⟩ : 86 ≤ K ∧ K ≤ 93 := by omega
  interval_cases K <;> norm_num [gainPoly]

/-- Failure for `61 ≤ k ≤ 86` and `n ≥ 286`. -/
theorem not_holds_middle_large {k n d : ℕ} (hk : 61 ≤ k) (hk' : k ≤ 86) (h : 286 ≤ n)
    (hd : 3 ≤ d) : ¬ WeakVarHolds n k d := by
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 2 := ⟨n - 2, by omega⟩
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have h2 : (284 : ℝ) ≤ M := by exact_mod_cast (by omega : 284 ≤ M)
  have h4 : (K : ℝ) ≤ 85 := by exact_mod_cast (by omega : K ≤ 85)
  refine not_holds_of_closed hd (M₀ := 284) (by norm_num) h2 (by linarith)
    (le_trans (by omega : 300 * (K + 1) ≤ 284 ^ 2) (Nat.pow_le_pow_left (by omega) 2)) ?_
  clear h h2 h4
  obtain ⟨hk, hk'⟩ : 60 ≤ K ∧ K ≤ 85 := by omega
  interval_cases K <;> norm_num [gainPoly]

end AutoMath.WeakVarAllK
