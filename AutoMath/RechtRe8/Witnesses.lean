module

public import AutoMath.RechtRe8.WitnessData
public import AutoMath.RechtRe8.WitnessFamily

-- Only the check for a copyright header is disabled.
set_option linter.style.header false
-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The nine examples

Six examples for the lower bound, with `n = 8, 9, …, 13` matrices of size `n`, and three examples
for the upper bound, with `n = 8, 9, 10` matrices of size `n + n (n - 1) / 2`. All data are
integers. The average of the matrices is `1`. The value of the quadratic form of the average over
distinct octuples at the vector that is one on the first `n` coordinates and zero elsewhere, divided
by the square of the length of the vector, is approximately

* `-1.6455`, `-1.4561`, `-1.2961`,
  `-1.1872`, `-1.0974`, `-1.0348` for the lower bound with `n = 8, 9, …, 13`;
* `1.8751`, `1.4136`, `1.1150` for the upper bound with `n = 8, 9, 10`.
-/

@[expose] public section

namespace AutoMath.RechtRe8

/-! ### The lower bound -/

/-- The lower bound fails for `n = 8` in every dimension `d ≥ 8`. -/
theorem not_lower_eight {d : ℕ} (hd : 8 ≤ d) : ¬ RechtRe8LowerHolds 8 d :=
  not_lower_of_chain (p := 6639) (q := 3623) (r := 1131) (s := -377) (c := 4000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) lowX_eight ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) hd

/-- The lower bound fails for `n = 9` in every dimension `d ≥ 9`. -/
theorem not_lower_nine {d : ℕ} (hd : 9 ≤ d) : ¬ RechtRe8LowerHolds 9 d :=
  not_lower_of_chain (p := 14648) (q := 8294) (r := 2471) (s := -706) (c := 9000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) lowX_nine ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) hd

/-- The lower bound fails for `n = 10` in every dimension `d ≥ 10`. -/
theorem not_lower_ten {d : ℕ} (hd : 10 ≤ d) : ¬ RechtRe8LowerHolds 10 d :=
  not_lower_of_chain (p := 1837) (q := 907) (r := 272) (s := -68) (c := 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) lowX_ten ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) hd

/-- The lower bound fails for `n = 11` in every dimension `d ≥ 11`. -/
theorem not_lower_eleven {d : ℕ} (hd : 11 ≤ d) : ¬ RechtRe8LowerHolds 11 d :=
  not_lower_of_chain (p := 810) (q := 403) (r := 117) (s := -26) (c := 440)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) lowX_eleven ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) hd

/-- The lower bound fails for `n = 12` in every dimension `d ≥ 12`. -/
theorem not_lower_twelve {d : ℕ} (hd : 12 ≤ d) : ¬ RechtRe8LowerHolds 12 d :=
  not_lower_of_chain (p := 12809) (q := 5381) (r := 1595) (s := -319) (c := 6000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) lowX_twelve ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) hd

/-- The lower bound fails for `n = 13` in every dimension `d ≥ 13`. -/
theorem not_lower_thirteen {d : ℕ} (hd : 13 ≤ d) : ¬ RechtRe8LowerHolds 13 d :=
  not_lower_of_chain (p := 28216) (q := 11732) (r := 3399) (s := -618) (c := 13000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) lowX_thirteen ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) hd

/-! ### The upper bound -/

/-- The upper bound fails for `n = 8` in every dimension `d ≥ 36`. -/
theorem not_upper_eight {d : ℕ} (hd : 36 ≤ d) : ¬ RechtRe8UpperHolds 8 d :=
  not_upper_of_chain (p := 25515) (q := 7875) (r := 2835) (s := -945) (c := 10080)
    (w₀ := 488) (w₁ := -1220) (w₂ := 7320)
    (P := 257191200) (Q := 4364640) (R := 28576800) (S := 2976960)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) upV_eight upT_eight
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (le_of_eq_of_le (by decide +kernel) hd)

/-- The upper bound fails for `n = 9` in every dimension `d ≥ 45`. -/
theorem not_upper_nine {d : ℕ} (hd : 45 ≤ d) : ¬ RechtRe8UpperHolds 9 d :=
  not_upper_of_chain (p := 30464) (q := 7532) (r := 2744) (s := -784) (c := 10080)
    (w₀ := 351) (w₁ := -1053) (w₂ := 7371)
    (P := 307077120) (Q := 3480372) (R := 27659520) (S := 2446164)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) upV_nine upT_nine
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (le_of_eq_of_le (by decide +kernel) hd)

/-- The upper bound fails for `n = 10` in every dimension `d ≥ 55`. -/
theorem not_upper_ten {d : ℕ} (hd : 55 ≤ d) : ¬ RechtRe8UpperHolds 10 d :=
  not_upper_of_chain (p := 4896) (q := 1056) (r := 384) (s := -96) (c := 1440)
    (w₀ := 38) (w₁ := -133) (w₂ := 1064)
    (P := 7050240) (Q := 65088) (R := 552960) (S := 43704)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) upV_ten upT_ten
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (le_of_eq_of_le (by decide +kernel) hd)

end AutoMath.RechtRe8
