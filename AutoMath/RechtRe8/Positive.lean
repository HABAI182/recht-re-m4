module

public import AutoMath.RechtRe8.Bounds
public import AutoMath.RechtRe8.LCert
public import AutoMath.RechtRe8.UCert

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The positive part for products of length eight

The two certificates give the lower bound for all `n ≥ 14` and the upper bound for all `n ≥ 11`, in
every dimension. Together they give the inequality for all `n ≥ 14`.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.RechtRe8

/-- The lower bound holds for all `n ≥ 14`. -/
theorem lower_of_fourteen_le {n : ℕ} (hn : 14 ≤ n) (d : ℕ) : RechtRe8LowerHolds n d := by
  intro A hA
  have h := bound_of_slice (σ := ((1 : ℤ) : ℝ)) (fun B hB hB1 =>
    L.cert.posSemidef (by norm_num) (by norm_num) (by norm_num) hn hB hB1) hA
  rwa [Int.cast_one, one_smul] at h

/-- The upper bound holds for all `n ≥ 11`. -/
theorem upper_of_eleven_le {n : ℕ} (hn : 11 ≤ n) (d : ℕ) : RechtRe8UpperHolds n d := by
  intro A hA
  have h := bound_of_slice (σ := ((-1 : ℤ) : ℝ)) (fun B hB hB1 =>
    U.cert.posSemidef (by norm_num) (by norm_num) (by norm_num) hn hB hB1) hA
  rwa [Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg] at h

/-- The Recht–Ré inequality for products of length eight holds for all `n ≥ 14`. -/
theorem holds_of_fourteen_le {n : ℕ} (hn : 14 ≤ n) (d : ℕ) : RechtRe8Holds n d :=
  holds_iff_lower_and_upper.mpr
    ⟨lower_of_fourteen_le hn d, upper_of_eleven_le (le_trans (by norm_num) hn) d⟩

end AutoMath.RechtRe8
