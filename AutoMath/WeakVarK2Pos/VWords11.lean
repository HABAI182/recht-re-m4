module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 11
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV7_01201 : walk (chkPoint certV) 2 3 [0, 1, 2, 0, 1] = true := by
  decide +kernel

theorem walkV7_01202 : walk (chkPoint certV) 2 3 [0, 1, 2, 0, 2] = true := by
  decide +kernel

theorem walkV7_01203 : walk (chkPoint certV) 2 4 [0, 1, 2, 0, 3] = true := by
  decide +kernel

theorem walkV7_01210 : walk (chkPoint certV) 2 3 [0, 1, 2, 1, 0] = true := by
  decide +kernel

theorem walkV7_01211 : walk (chkPoint certV) 2 3 [0, 1, 2, 1, 1] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
