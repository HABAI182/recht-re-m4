module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 35
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV8_012303 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 0, 3] = true := by
  decide +kernel

theorem walkV8_012304 : walk (chkPoint certV) 2 5 [0, 1, 2, 3, 0, 4] = true := by
  decide +kernel

theorem walkV8_012310 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 1, 0] = true := by
  decide +kernel

theorem walkV8_012311 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 1, 1] = true := by
  decide +kernel

theorem walkV8_012312 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 1, 2] = true := by
  decide +kernel

theorem walkV8_012313 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 1, 3] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
