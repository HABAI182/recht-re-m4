module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 16
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV8_00012 : walk (chkPoint certV) 3 3 [0, 0, 0, 1, 2] = true := by
  decide +kernel

theorem walkV8_00100 : walk (chkPoint certV) 3 2 [0, 0, 1, 0, 0] = true := by
  decide +kernel

theorem walkV8_00101 : walk (chkPoint certV) 3 2 [0, 0, 1, 0, 1] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
