module

public import AutoMath.RechtRe7.CounterexampleLower
public import AutoMath.RechtRe7.CounterexampleUpper
public import AutoMath.RechtRe7.Positive

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The exact thresholds in the Recht–Ré inequality for products of length seven

The positive part comes from the two certificates and the negative part from the six examples. The
inequality is the conjunction of its lower and its upper bound, so it fails whenever one of
them does.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.RechtRe7

/-- The inequality fails for `n = 7` in every dimension `d ≥ 3`. -/
theorem not_holds_seven {d : ℕ} (hd : 3 ≤ d) : ¬ RechtRe7Holds 7 d :=
  fun H => not_upper_seven hd (holds_iff_lower_and_upper.mp H).2

/-- The inequality fails for `n = 8` in every dimension `d ≥ 8`. -/
theorem not_holds_eight {d : ℕ} (hd : 8 ≤ d) : ¬ RechtRe7Holds 8 d :=
  fun H => not_lower_eight hd (holds_iff_lower_and_upper.mp H).1

/-- The inequality fails for `n = 9` in every dimension `d ≥ 9`. -/
theorem not_holds_nine {d : ℕ} (hd : 9 ≤ d) : ¬ RechtRe7Holds 9 d :=
  fun H => not_lower_nine hd (holds_iff_lower_and_upper.mp H).1

/-- The inequality fails for `n = 10` in every dimension `d ≥ 10`. -/
theorem not_holds_ten {d : ℕ} (hd : 10 ≤ d) : ¬ RechtRe7Holds 10 d :=
  fun H => not_lower_ten hd (holds_iff_lower_and_upper.mp H).1

/-- The exact thresholds for products of length seven. -/
theorem target_proof : TargetProp :=
  ⟨fun _ d hn _ => ⟨holds_of_eleven_le hn d, lower_of_eleven_le hn d⟩,
    fun _ d hn _ => upper_of_nine_le hn d,
    fun _ hd => ⟨not_holds_seven hd, not_upper_seven hd⟩,
    fun _ hd => not_lower_seven hd,
    fun _ hd => ⟨not_holds_eight hd, not_lower_eight hd⟩,
    fun _ hd => not_upper_eight hd,
    fun _ hd => ⟨not_holds_nine hd, not_lower_nine hd⟩,
    fun _ hd => ⟨not_holds_ten hd, not_lower_ten hd⟩⟩

/-- For `n ≥ 7` and `d ≥ 10`, the inequality and the lower bound hold exactly when `n ≥ 11`, and the
upper bound holds exactly when `n ≥ 9`. -/
theorem exact_thresholds (n d : ℕ) (hn : 7 ≤ n) (hd : 10 ≤ d) :
    (RechtRe7Holds n d ↔ 11 ≤ n) ∧ (RechtRe7LowerHolds n d ↔ 11 ≤ n) ∧
      (RechtRe7UpperHolds n d ↔ 9 ≤ n) :=
  holds_iff_of_targetProp target_proof n d hn hd

/-- The right-hand side of the inequality is the norm of the seventh power of the average. -/
theorem norm_avgAll_pow {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, (A i).PosSemidef) : ‖avgAll n d A ^ 7‖ = ‖avgAll n d A‖ ^ 7 :=
  CFC.norm_pow (𝕜 := ℝ) (p := IsSelfAdjoint) _ 7 (by norm_num)
    ((Matrix.posSemidef_sum _ fun i _ => hA i).smul (by positivity)).isHermitian

end AutoMath.RechtRe7
