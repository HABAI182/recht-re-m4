module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 31
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV8_01211 : walk (chkPoint certV) 3 3 [0, 1, 2, 1, 1] = true := by
  decide +kernel

theorem walkV8_01212 : walk (chkPoint certV) 3 3 [0, 1, 2, 1, 2] = true := by
  decide +kernel

theorem walkV8_012130 : walk (chkPoint certV) 2 4 [0, 1, 2, 1, 3, 0] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
