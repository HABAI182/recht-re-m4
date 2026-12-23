module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 38
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV8_012341 : walk (chkPoint certV) 2 5 [0, 1, 2, 3, 4, 1] = true := by
  decide +kernel

theorem walkV8_012342 : walk (chkPoint certV) 2 5 [0, 1, 2, 3, 4, 2] = true := by
  decide +kernel

theorem walkV8_012343 : walk (chkPoint certV) 2 5 [0, 1, 2, 3, 4, 3] = true := by
  decide +kernel

theorem walkV8_012344 : walk (chkPoint certV) 2 5 [0, 1, 2, 3, 4, 4] = true := by
  decide +kernel

theorem walkV8_012345 : walk (chkPoint certV) 2 6 [0, 1, 2, 3, 4, 5] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
