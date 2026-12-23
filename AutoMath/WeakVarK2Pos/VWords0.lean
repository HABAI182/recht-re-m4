module

public import AutoMath.WeakVarK2Pos.VData

/-!
# The word identity for `n = 38`, part 0
-/

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV0_nil : walk (chkPoint certV) 0 0 [] = true := by
  decide +kernel

theorem walkV1_nil : walk (chkPoint certV) 1 0 [] = true := by
  decide +kernel

theorem walkV2_nil : walk (chkPoint certV) 2 0 [] = true := by
  decide +kernel

theorem walkV3_nil : walk (chkPoint certV) 3 0 [] = true := by
  decide +kernel

theorem walkV4_nil : walk (chkPoint certV) 4 0 [] = true := by
  decide +kernel

theorem walkV5_00 : walk (chkPoint certV) 3 1 [0, 0] = true := by
  decide +kernel

end AutoMath.WeakVarK2Pos
