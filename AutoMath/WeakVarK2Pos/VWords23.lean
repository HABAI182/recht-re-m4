module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 23
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV8_01021 : walk (chkPoint certV) 3 3 [0, 1, 0, 2, 1] = true := by
  decide +kernel

theorem walkV8_01022 : walk (chkPoint certV) 3 3 [0, 1, 0, 2, 2] = true := by
  decide +kernel

theorem walkV8_010230 : walk (chkPoint certV) 2 4 [0, 1, 0, 2, 3, 0] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
