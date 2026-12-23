module

public import AutoMath.WeakVarK2Pos.UData

/-!
# The word identity for `2 ≤ n ≤ 37`, part 0
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkU0_nil : walk (chkPoly certU) 0 0 [] = true := by
  decide +kernel

theorem walkU1_nil : walk (chkPoly certU) 1 0 [] = true := by
  decide +kernel

theorem walkU2_nil : walk (chkPoly certU) 2 0 [] = true := by
  decide +kernel

theorem walkU3_nil : walk (chkPoly certU) 3 0 [] = true := by
  decide +kernel

theorem walkU4_nil : walk (chkPoly certU) 4 0 [] = true := by
  decide +kernel

theorem walkU5_00 : walk (chkPoly certU) 3 1 [0, 0] = true := by
  decide +kernel

theorem walkU5_01 : walk (chkPoly certU) 3 2 [0, 1] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
