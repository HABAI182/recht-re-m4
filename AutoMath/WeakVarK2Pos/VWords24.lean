module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 24
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV8_010231 : walk (chkPoint certV) 2 4 [0, 1, 0, 2, 3, 1] = true := by
  decide +kernel

theorem walkV8_010232 : walk (chkPoint certV) 2 4 [0, 1, 0, 2, 3, 2] = true := by
  decide +kernel

theorem walkV8_010233 : walk (chkPoint certV) 2 4 [0, 1, 0, 2, 3, 3] = true := by
  decide +kernel

theorem walkV8_010234 : walk (chkPoint certV) 2 5 [0, 1, 0, 2, 3, 4] = true := by
  decide +kernel

theorem walkV8_01100 : walk (chkPoint certV) 3 2 [0, 1, 1, 0, 0] = true := by
  decide +kernel

theorem walkV8_01101 : walk (chkPoint certV) 3 2 [0, 1, 1, 0, 1] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
