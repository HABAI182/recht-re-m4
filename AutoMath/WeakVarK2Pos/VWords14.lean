module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 14
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV7_01232 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 2] = true := by
  decide +kernel

theorem walkV7_01233 : walk (chkPoint certV) 2 4 [0, 1, 2, 3, 3] = true := by
  decide +kernel

theorem walkV7_01234 : walk (chkPoint certV) 2 5 [0, 1, 2, 3, 4] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
