module

public import AutoMath.WeakVarK2Pos.UData

/-!
# The word identity for `2 ≤ n ≤ 37`, part 2
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkU6_012 : walk (chkPoly certU) 3 3 [0, 1, 2] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
