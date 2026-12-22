module

public import AutoMath.RechtRe7.Bounds
public import AutoMath.RechtRe7.LCert
public import AutoMath.RechtRe7.UCert

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The positive part for products of length seven

The two certificates give the lower bound for all `n ≥ 11` and the upper bound for all `n ≥ 9`, in
every dimension. Together they give the inequality for all `n ≥ 11`.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.RechtRe7

/-- The lower bound holds for all `n ≥ 11`. -/
theorem lower_of_eleven_le {n : ℕ} (hn : 11 ≤ n) (d : ℕ) : RechtRe7LowerHolds n d := by
  intro A hA
  have h := bound_of_slice (σ := ((1 : ℤ) : ℝ)) (fun B hB hB1 =>
    L.cert.posSemidef (by norm_num) (by norm_num) (by norm_num) hn hB hB1) hA
  rwa [Int.cast_one, one_smul] at h

/-- The upper bound holds for all `n ≥ 9`. -/
theorem upper_of_nine_le {n : ℕ} (hn : 9 ≤ n) (d : ℕ) : RechtRe7UpperHolds n d := by
  intro A hA
  have h := bound_of_slice (σ := ((-1 : ℤ) : ℝ)) (fun B hB hB1 =>
    U.cert.posSemidef (by norm_num) (by norm_num) (by norm_num) hn hB hB1) hA
  rwa [Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg] at h

/-- The Recht–Ré inequality for products of length seven holds for all `n ≥ 11`. -/
theorem holds_of_eleven_le {n : ℕ} (hn : 11 ≤ n) (d : ℕ) : RechtRe7Holds n d :=
  holds_iff_lower_and_upper.mpr
    ⟨lower_of_eleven_le hn d, upper_of_nine_le (le_trans (by norm_num) hn) d⟩

end AutoMath.RechtRe7
