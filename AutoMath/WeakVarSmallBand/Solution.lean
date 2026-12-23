module

public import AutoMath.WeakVarSmallBand.Statement
public import AutoMath.WeakVarSmallBand.Analytic
public import AutoMath.WeakVarSmallBand.Rows

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The second Recht–Ré inequality fails when `k` is at least a fixed fraction of `n`

The rows `n ≤ 220` are checked exactly, and `n ≥ 221` follows from the analytic bound.
-/

@[expose] public section

namespace AutoMath.WeakVarSmallBand

open AutoMath.WeakVarK2 (WeakVarHolds)

/-- Failure in the first range. -/
theorem not_holds_half {k n d : ℕ} (hk : 7 ≤ k) (hkn : k ≤ n) (h : n + 7 ≤ 2 * k) (hnd : n ≤ d) :
    ¬ WeakVarHolds n k d := by
  refine not_holds_of_state (by omega) (by omega) hkn hnd ?_
  rcases le_or_gt n 220 with hn | hn
  · exact rows (by omega) hn (by unfold kmin; split_ifs <;> omega) hkn
  · exact one_lt_of_large hn (by omega)

/-- Failure in the second range. -/
theorem not_holds_slope {k n d : ℕ} (hn : 33 ≤ n) (hkn : k ≤ n) (h : 5 * n + 110 ≤ 12 * k)
    (hnd : n ≤ d) : ¬ WeakVarHolds n k d := by
  refine not_holds_of_state (by omega) (by omega) hkn hnd ?_
  rcases le_or_gt n 220 with hn | hn
  · exact rows (by omega) hn (by unfold kmin; split_ifs <;> omega) hkn
  · exact one_lt_of_large hn h

/-- Failure in the third range. -/
theorem not_holds_middle {k n d : ℕ} (hk : 61 ≤ k) (hk' : k ≤ 94) (hkn : k ≤ n)
    (h : 9 * n + 84 ≤ 22 * k) (hnd : n ≤ d) : ¬ WeakVarHolds n k d :=
  not_holds_of_state (by omega) (by omega) hkn hnd
    (rows (by omega) (by omega) (by unfold kmin; split_ifs <;> omega) hkn)

theorem target_proof : TargetProp :=
  ⟨fun _ _ _ hk hkn h hnd => not_holds_half hk hkn h hnd,
    fun _ _ _ hn hkn h hnd => not_holds_slope hn hkn h hnd,
    fun _ _ _ hk hk' hkn h hnd => not_holds_middle hk hk' hkn h hnd⟩

end AutoMath.WeakVarSmallBand
