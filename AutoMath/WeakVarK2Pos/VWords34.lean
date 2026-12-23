module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 34
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV8_012231 : walk (chkPoint certV) 2 4 [0, 1, 2, 2, 3, 1] = true := by
  decide +kernel

theorem walkV8_012232 : walk (chkPoint certV) 2 4 [0, 1, 2, 2, 3, 2] = true := by
  decide +kernel

theorem walkV8_012233 : walk (chkPoint certV) 2 4 [0, 1, 2, 2, 3, 3] = true := by
  decide +kernel

theorem walkV8_012234 : walk (chkPoint certV) 2 5 [0, 1, 2, 2, 3, 4] = true := by
  decide +kernel

theorem walkV8_012300 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 0, 0] = true := by
  decide +kernel

theorem walkV8_012301 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 0, 1] = true := by
  decide +kernel

theorem walkV8_012302 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 0, 2] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
