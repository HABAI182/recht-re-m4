module

public import AutoMath.WeakVarK2Pos.Statement
public import AutoMath.WeakVarK2Pos.Criterion
public import AutoMath.WeakVarK2Pos.UCert
public import AutoMath.WeakVarK2Pos.VCert
public import AutoMath.WeakVarK2Sharp.Solution

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The second Recht–Ré inequality for `k = 2`

For `2 ≤ n ≤ 37` the inequality follows from one certificate that is polynomial in `n`, and for
`n = 38` from a second certificate. The constants for Lemma K are `(202 + n) / 127` and
`15505 / 8192`. For `n ≥ 39` the failure is `AutoMath.WeakVarK2Sharp.target_proof`.
-/

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.WeakVarK2 (WeakVarHolds)

variable {n d : ℕ}

/-- The constant `(202 + n) / 127` is allowed in Lemma K. -/
theorem cut_le (h2 : 2 ≤ n) (h37 : n ≤ 37) :
    (n : ℝ) ≤ (2 * ((202 + (n : ℝ)) / 127) ^ 2 - 1) ^ 2 := by
  interval_cases n <;> norm_num

theorem holds_of_le_37 (h2 : 2 ≤ n) (h37 : n ≤ 37) : WeakVarHolds n 2 d := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine weakVarHolds_of_valid h2 (validU h2 h37) (c := (202 + n) / 127) ?_ ?_ ?_ ?_ ?_
    (by positivity) ?_ (cut_le h2 h37)
  · norm_num [certU]
  · simp only [certU, RechtReL7Core.ZPoly.evalIn_cons, RechtReL7Core.ZPoly.evalIn_nil]
    push_cast
    ring_nf
    positivity
  · simp only [certU, RechtReL7Core.ZPoly.evalIn_cons, RechtReL7Core.ZPoly.evalIn_nil]
    push_cast
    ring
  · simp only [certU, RechtReL7Core.ZPoly.evalIn_cons, RechtReL7Core.ZPoly.evalIn_nil]
    push_cast
    ring
  · simp only [certU, RechtReL7Core.ZPoly.evalIn_cons, RechtReL7Core.ZPoly.evalIn_nil]
    push_cast
    ring
  · have h1 : (1 : ℝ) ≤ (202 + n) / 127 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    nlinarith

theorem holds_38 : WeakVarHolds 38 2 d := by
  refine weakVarHolds_of_valid (by norm_num) validV (c := 15505 / 8192) ?_ ?_ ?_ ?_ ?_
    (by norm_num) (by norm_num) (by norm_num)
  all_goals norm_num [certV]

/-- The second Recht–Ré inequality holds for `k = 2` and `2 ≤ n ≤ 38` in every dimension. -/
theorem holds_of_le (h2 : 2 ≤ n) (h38 : n ≤ 38) : WeakVarHolds n 2 d := by
  rcases h38.lt_or_eq with h | rfl
  · exact holds_of_le_37 h2 (Nat.le_of_lt_succ h)
  · exact holds_38

theorem target_proof : TargetProp :=
  ⟨fun _ _ h2 h38 _ => holds_of_le h2 h38, fun n d h2 hd =>
    ⟨fun h => not_lt.mp fun h39 => WeakVarK2Sharp.target_proof n d h39 hd h,
      fun h38 => holds_of_le h2 h38⟩⟩

end AutoMath.WeakVarK2Pos
