module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 36
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV8_012314 : walk (chkPoint certV) 2 5 [0, 1, 2, 3, 1, 4] = true := by
  decide +kernel

theorem walkV8_012320 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 2, 0] = true := by
  decide +kernel

theorem walkV8_012321 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 2, 1] = true := by
  decide +kernel

theorem walkV8_012322 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 2, 2] = true := by
  decide +kernel

theorem walkV8_012323 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 2, 3] = true := by
  decide +kernel

theorem walkV8_012324 : walk (chkPoint certV) 2 5 [0, 1, 2, 3, 2, 4] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
