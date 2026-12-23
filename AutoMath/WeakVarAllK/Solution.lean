module

public import AutoMath.WeakVarAllK.Statement
public import AutoMath.WeakVarAllK.ClosedCases
public import AutoMath.WeakVarAllK.Rows
public import AutoMath.WeakVarAllK.HopChain
public import AutoMath.WeakVarSmallBand.Solution

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The second Recht–Ré inequality fails for all `k ≥ 61` and, for every `k ≥ 2`, for all large `n`

For `k ≥ 61` the two-sign family covers the values of `n` above a line, and the permutation family
of `AutoMath.WeakVarSmallBand` covers the values below it. For `k ≤ 60` a chain of hops and jumps
covers `n ≥ 2 ^ (31 k)`.
-/

public section

namespace AutoMath.WeakVarAllK

open AutoMath.WeakVarK2 (WeakVarHolds)

theorem not_holds_middle {k n d : ℕ} (hk : 61 ≤ k) (hk' : k ≤ 94) (h : 22 * k < 9 * n + 84)
    (hd : 3 ≤ d) : ¬ WeakVarHolds n k d := by
  rcases Nat.lt_or_ge 86 k with h1 | h1
  · exact not_holds_middle_high h1 hk' h hd
  rcases Nat.lt_or_ge 285 n with h2 | h2
  · exact not_holds_middle_large hk h1 h2 hd
  · exact not_holds_middle_small hk h1 h h2 hd

theorem not_holds_all {k n d : ℕ} (hk : 61 ≤ k) (hkn : k ≤ n) (hnd : n ≤ d) :
    ¬ WeakVarHolds n k d := by
  rcases Nat.lt_or_ge 94 k with h1 | h1
  · rcases Nat.lt_or_ge (12 * k) (5 * n + 110) with h2 | h2
    · exact not_holds_slope h1 h2 (by omega)
    · exact WeakVarSmallBand.not_holds_slope (by omega) hkn h2 hnd
  · rcases Nat.lt_or_ge (22 * k) (9 * n + 84) with h2 | h2
    · exact not_holds_middle hk h1 h2 (by omega)
    · exact WeakVarSmallBand.not_holds_middle hk h1 hkn h2 hnd

theorem not_holds_large {k n d : ℕ} (hk : 2 ≤ k) (hn : 2 ^ (31 * k) ≤ n)
    (hd : 2 ^ (31 * k) ≤ d) : ¬ WeakVarHolds n k d := by
  rcases Nat.lt_or_ge 60 k with h1 | h1
  · have h2 : 31 * k < 2 ^ (31 * k) := Nat.lt_two_pow_self
    rcases Nat.lt_or_ge 94 k with h3 | h3
    · exact not_holds_slope h3 (by omega) (by omega)
    · exact not_holds_middle h1 h3 (by omega) (by omega)
  · exact not_holds_chain hk h1 hn hd

theorem target_proof : TargetProp :=
  ⟨fun _ _ _ => not_holds_all, fun _ _ _ => not_holds_slope, fun _ _ _ => not_holds_middle,
    fun _ _ _ => not_holds_large⟩

end AutoMath.WeakVarAllK
