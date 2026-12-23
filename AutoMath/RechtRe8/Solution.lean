module

public import AutoMath.RechtRe8.Positive
public import AutoMath.RechtRe8.Witnesses

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The exact thresholds in the Recht–Ré inequality for products of length eight

The positive part comes from the two certificates and the negative part from the nine examples. The
inequality is the conjunction of its lower and its upper bound, so it fails whenever one of
them does.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.RechtRe8

/-- The lower bound fails for `n = 8, 9, …, 13` in every dimension `d ≥ n`. -/
theorem not_lower {n d : ℕ} (h8 : 8 ≤ n) (h13 : n ≤ 13) (hd : n ≤ d) :
    ¬ RechtRe8LowerHolds n d := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
    n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by omega
  · exact not_lower_eight hd
  · exact not_lower_nine hd
  · exact not_lower_ten hd
  · exact not_lower_eleven hd
  · exact not_lower_twelve hd
  · exact not_lower_thirteen hd

/-- The inequality fails for `n = 8, 9, …, 13` in every dimension `d ≥ n`. -/
theorem not_holds {n d : ℕ} (h8 : 8 ≤ n) (h13 : n ≤ 13) (hd : n ≤ d) : ¬ RechtRe8Holds n d :=
  fun H => not_lower h8 h13 hd (holds_iff_lower_and_upper.mp H).1

/-- The exact thresholds for products of length eight. -/
theorem target_proof : TargetProp :=
  ⟨fun _ d hn _ => ⟨holds_of_fourteen_le hn d, lower_of_fourteen_le hn d⟩,
    fun _ d hn _ => upper_of_eleven_le hn d,
    fun _ _ h8 h13 hd => ⟨not_holds h8 h13 hd, not_lower h8 h13 hd⟩,
    fun _ hd => not_upper_eight hd, fun _ hd => not_upper_nine hd, fun _ hd => not_upper_ten hd⟩

/-- For `n ≥ 8` and `d ≥ 13`, the inequality and the lower bound hold exactly when `n ≥ 14`. For
`n ≥ 8` and `d ≥ 55`, the upper bound holds exactly when `n ≥ 11`. -/
theorem exact_thresholds (n d : ℕ) (hn : 8 ≤ n) (hd : 13 ≤ d) :
    (RechtRe8Holds n d ↔ 14 ≤ n) ∧ (RechtRe8LowerHolds n d ↔ 14 ≤ n) ∧
      (55 ≤ d → (RechtRe8UpperHolds n d ↔ 11 ≤ n)) :=
  holds_iff_of_targetProp target_proof n d hn hd

/-- The right-hand side of the inequality is the norm of the eighth power of the average. -/
theorem norm_avgAll_pow {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, (A i).PosSemidef) : ‖avgAll n d A ^ 8‖ = ‖avgAll n d A‖ ^ 8 :=
  CFC.norm_pow (𝕜 := ℝ) (p := IsSelfAdjoint) _ 8 (by norm_num)
    ((Matrix.posSemidef_sum _ fun i _ => hA i).smul (by positivity)).isHermitian

end AutoMath.RechtRe8
