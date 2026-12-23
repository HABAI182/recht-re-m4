module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 37
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV8_012330 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 3, 0] = true := by
  decide +kernel

theorem walkV8_012331 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 3, 1] = true := by
  decide +kernel

theorem walkV8_012332 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 3, 2] = true := by
  decide +kernel

theorem walkV8_012333 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 3, 3] = true := by
  decide +kernel

theorem walkV8_012334 : walk (chkPoint certV) 2 5 [0, 1, 2, 3, 3, 4] = true := by
  decide +kernel

theorem walkV8_012340 : walk (chkPoint certV) 2 5 [0, 1, 2, 3, 4, 0] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
