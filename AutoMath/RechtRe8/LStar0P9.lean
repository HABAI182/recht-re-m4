module

public import AutoMath.RechtRe8.LKernel0
public import AutoMath.RechtRe8.LLevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 0 marked letters, part 9, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star0_44_2 :
    starPre t0 D0 levs0 14 0 4 [[0, 1, 0, 2], [0, 1, 1, 0], [0, 1, 1, 1]] = true := by
  decide +kernel

theorem star0_44_3 :
    starPre t0 D0 levs0 14 0 4 [[0, 1, 1, 2]] = true := by
  decide +kernel

theorem star0_44_4 :
    starPre t0 D0 levs0 14 0 4 [[0, 1, 2, 0]] = true := by
  decide +kernel

end AutoMath.RechtRe8.L
