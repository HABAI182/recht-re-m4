module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 17
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV8_00102 : walk (chkPoint certV) 3 3 [0, 0, 1, 0, 2] = true := by
  decide +kernel

theorem walkV8_00110 : walk (chkPoint certV) 3 2 [0, 0, 1, 1, 0] = true := by
  decide +kernel

theorem walkV8_00111 : walk (chkPoint certV) 3 2 [0, 0, 1, 1, 1] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
