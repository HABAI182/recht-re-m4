module

public import AutoMath.RechtRe6.Counterexample
public import AutoMath.RechtRe6.Positive

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The exact thresholds in the Recht–Ré inequality for products of length six

The positive part comes from the two certificates and the negative part from the three examples. The
inequality is the conjunction of its lower and its upper bound, so it fails whenever the lower bound
does.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.RechtRe6

/-- The inequality fails for `n = 6` in every dimension `d ≥ 2`. -/
theorem not_holds_six {d : ℕ} (hd : 2 ≤ d) : ¬ RechtRe6Holds 6 d :=
  fun H => not_lower_six hd (holds_iff_lower_and_upper.mp H).1

/-- The inequality fails for `n = 7` in every dimension `d ≥ 7`. -/
theorem not_holds_seven {d : ℕ} (hd : 7 ≤ d) : ¬ RechtRe6Holds 7 d :=
  fun H => not_lower_seven hd (holds_iff_lower_and_upper.mp H).1

/-- The exact thresholds for products of length six. -/
theorem target_proof : TargetProp :=
  ⟨fun _ d hn _ => ⟨holds_of_eight_le hn d, lower_of_eight_le hn d⟩,
    fun _ d hn _ => upper_of_seven_le hn d,
    fun _ hd => ⟨not_holds_six hd, not_lower_six hd⟩,
    fun _ hd => not_upper_six hd,
    fun _ hd => ⟨not_holds_seven hd, not_lower_seven hd⟩⟩

/-- For `n ≥ 6` and `d ≥ 7`, the inequality and the lower bound hold exactly when `n ≥ 8`, and the
upper bound holds exactly when `n ≥ 7`. -/
theorem exact_thresholds (n d : ℕ) (hn : 6 ≤ n) (hd : 7 ≤ d) :
    (RechtRe6Holds n d ↔ 8 ≤ n) ∧ (RechtRe6LowerHolds n d ↔ 8 ≤ n) ∧
      (RechtRe6UpperHolds n d ↔ 7 ≤ n) :=
  holds_iff_of_targetProp target_proof n d hn hd

/-- The right-hand side of the inequality is the norm of the sixth power of the average. -/
theorem norm_avgAll_pow {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, (A i).PosSemidef) : ‖avgAll n d A ^ 6‖ = ‖avgAll n d A‖ ^ 6 :=
  CFC.norm_pow (𝕜 := ℝ) (p := IsSelfAdjoint) _ 6 (by norm_num)
    ((Matrix.posSemidef_sum _ fun i _ => hA i).smul (by positivity)).isHermitian

end AutoMath.RechtRe6
