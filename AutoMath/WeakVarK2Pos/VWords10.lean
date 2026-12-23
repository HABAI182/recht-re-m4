module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 10
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV7_01120 : walk (chkPoint certV) 2 3 [0, 1, 1, 2, 0] = true := by
  decide +kernel

theorem walkV7_01121 : walk (chkPoint certV) 2 3 [0, 1, 1, 2, 1] = true := by
  decide +kernel

theorem walkV7_01122 : walk (chkPoint certV) 2 3 [0, 1, 1, 2, 2] = true := by
  decide +kernel

theorem walkV7_01123 : walk (chkPoint certV) 2 4 [0, 1, 1, 2, 3] = true := by
  decide +kernel

theorem walkV7_01200 : walk (chkPoint certV) 2 3 [0, 1, 2, 0, 0] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
