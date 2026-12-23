module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 3
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV6_0102 : walk (chkPoint certV) 2 3 [0, 1, 0, 2] = true := by
  decide +kernel

theorem walkV6_0110 : walk (chkPoint certV) 2 2 [0, 1, 1, 0] = true := by
  decide +kernel

theorem walkV6_0111 : walk (chkPoint certV) 2 2 [0, 1, 1, 1] = true := by
  decide +kernel

theorem walkV6_0112 : walk (chkPoint certV) 2 3 [0, 1, 1, 2] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
