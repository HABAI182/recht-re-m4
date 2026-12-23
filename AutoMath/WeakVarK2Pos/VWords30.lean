module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 30
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV8_012031 : walk (chkPoint certV) 2 4 [0, 1, 2, 0, 3, 1] = true := by
  decide +kernel

theorem walkV8_012032 : walk (chkPoint certV) 2 4 [0, 1, 2, 0, 3, 2] = true := by
  decide +kernel

theorem walkV8_012033 : walk (chkPoint certV) 2 4 [0, 1, 2, 0, 3, 3] = true := by
  decide +kernel

theorem walkV8_012034 : walk (chkPoint certV) 2 5 [0, 1, 2, 0, 3, 4] = true := by
  decide +kernel

theorem walkV8_01210 : walk (chkPoint certV) 3 3 [0, 1, 2, 1, 0] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
