module

public import AutoMath.RechtRe6.Bounds
public import AutoMath.RechtRe6.LCert
public import AutoMath.RechtRe6.UCert

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The positive part for products of length six

The two certificates give the lower bound for all `n ≥ 8` and the upper bound for all `n ≥ 7`, in
every dimension. Together they give the inequality for all `n ≥ 8`.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.RechtRe6

/-- The lower bound holds for all `n ≥ 8`. -/
theorem lower_of_eight_le {n : ℕ} (hn : 8 ≤ n) (d : ℕ) : RechtRe6LowerHolds n d := by
  intro A hA
  have h := bound_of_slice (σ := ((1 : ℤ) : ℝ)) (fun B hB hB1 =>
    L.cert.posSemidef (by norm_num) (by norm_num) (by norm_num) hn hB hB1) hA
  rwa [Int.cast_one, one_smul] at h

/-- The upper bound holds for all `n ≥ 7`. -/
theorem upper_of_seven_le {n : ℕ} (hn : 7 ≤ n) (d : ℕ) : RechtRe6UpperHolds n d := by
  intro A hA
  have h := bound_of_slice (σ := ((-1 : ℤ) : ℝ)) (fun B hB hB1 =>
    U.cert.posSemidef (by norm_num) (by norm_num) (by norm_num) hn hB hB1) hA
  rwa [Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg] at h

/-- The Recht–Ré inequality for products of length six holds for all `n ≥ 8`. -/
theorem holds_of_eight_le {n : ℕ} (hn : 8 ≤ n) (d : ℕ) : RechtRe6Holds n d :=
  holds_iff_lower_and_upper.mpr
    ⟨lower_of_eight_le hn d, upper_of_seven_le ((Nat.le_succ 7).trans hn) d⟩

end AutoMath.RechtRe6
