module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 8
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV7_0101 : walk (chkPoint certV) 3 2 [0, 1, 0, 1] = true := by
  decide +kernel

theorem walkV7_01020 : walk (chkPoint certV) 2 3 [0, 1, 0, 2, 0] = true := by
  decide +kernel

theorem walkV7_01021 : walk (chkPoint certV) 2 3 [0, 1, 0, 2, 1] = true := by
  decide +kernel

theorem walkV7_01022 : walk (chkPoint certV) 2 3 [0, 1, 0, 2, 2] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
