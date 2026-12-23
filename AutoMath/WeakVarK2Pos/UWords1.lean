module

public import AutoMath.WeakVarK2Pos.UData

/-!
# The word identity for `2 ≤ n ≤ 37`, part 1
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkU6_00 : walk (chkPoly certU) 4 1 [0, 0] = true := by
  decide +kernel

theorem walkU6_010 : walk (chkPoly certU) 3 2 [0, 1, 0] = true := by
  decide +kernel

theorem walkU6_011 : walk (chkPoly certU) 3 2 [0, 1, 1] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
