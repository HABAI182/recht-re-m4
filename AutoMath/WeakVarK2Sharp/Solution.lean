module

public import AutoMath.WeakVarK2Sharp.Statement
public import AutoMath.WeakVarK2Sharp.PairModel
public import AutoMath.WeakVarK2Sharp.Data

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Failure of the second Recht–Ré inequality for `k = 2` and every `n ≥ 39`

For `n ≥ 52` this is `AutoMath.WeakVarK2.target_proof`. For `39 ≤ n ≤ 51` it is
`not_holds_of_good`, applied to one set of integers for each `n`.
-/

@[expose] public section

namespace AutoMath.WeakVarK2Sharp

open AutoMath.WeakVarK2 (WeakVarHolds)

/-- The second Recht–Ré inequality fails for `k = 2`, every `n ≥ 39` and `d ≥ 1 + n (n - 1)`. -/
theorem weakVarK2_fails (n d : ℕ) (hn : 39 ≤ n) (hd : 1 + n * (n - 1) ≤ d) :
    ¬ WeakVarHolds n 2 d := by
  rcases Nat.lt_or_ge n 52 with h | h
  · interval_cases n
    · exact not_holds_of_good par39 rfl (by norm_num) hd (by norm_num) good39
    · exact not_holds_of_good par40 rfl (by norm_num) hd (by norm_num) good40
    · exact not_holds_of_good par41 rfl (by norm_num) hd (by norm_num) good41
    · exact not_holds_of_good par42 rfl (by norm_num) hd (by norm_num) good42
    · exact not_holds_of_good par43 rfl (by norm_num) hd (by norm_num) good43
    · exact not_holds_of_good par44 rfl (by norm_num) hd (by norm_num) good44
    · exact not_holds_of_good par45 rfl (by norm_num) hd (by norm_num) good45
    · exact not_holds_of_good par46 rfl (by norm_num) hd (by norm_num) good46
    · exact not_holds_of_good par47 rfl (by norm_num) hd (by norm_num) good47
    · exact not_holds_of_good par48 rfl (by norm_num) hd (by norm_num) good48
    · exact not_holds_of_good par49 rfl (by norm_num) hd (by norm_num) good49
    · exact not_holds_of_good par50 rfl (by norm_num) hd (by norm_num) good50
    · exact not_holds_of_good par51 rfl (by norm_num) hd (by norm_num) good51
  · exact WeakVarK2.target_proof n d h
      ((Nat.le_mul_of_pos_left _ (by omega)).trans ((Nat.le_add_left _ _).trans hd))

theorem target_proof : TargetProp := weakVarK2_fails

end AutoMath.WeakVarK2Sharp
