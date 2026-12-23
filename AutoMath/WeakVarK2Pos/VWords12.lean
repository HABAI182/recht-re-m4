module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 12
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV7_01212 : walk (chkPoint certV) 2 3 [0, 1, 2, 1, 2] = true := by
  decide +kernel

theorem walkV7_01213 : walk (chkPoint certV) 2 4 [0, 1, 2, 1, 3] = true := by
  decide +kernel

theorem walkV7_01220 : walk (chkPoint certV) 2 3 [0, 1, 2, 2, 0] = true := by
  decide +kernel

theorem walkV7_01221 : walk (chkPoint certV) 2 3 [0, 1, 2, 2, 1] = true := by
  decide +kernel

theorem walkV7_01222 : walk (chkPoint certV) 2 3 [0, 1, 2, 2, 2] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
