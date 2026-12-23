module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 13
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV7_01223 : walk (chkPoint certV) 2 4 [0, 1, 2, 2, 3] = true := by
  decide +kernel

theorem walkV7_01230 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 0] = true := by
  decide +kernel

theorem walkV7_01231 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 1] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
