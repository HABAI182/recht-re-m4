module

public import AutoMath.RechtRe8.LKernel0
public import AutoMath.RechtRe8.LLevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 0 marked letters, part 10, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star0_44_5 :
    starPre t0 D0 levs0 14 0 4 [[0, 1, 2, 1]] = true := by
  decide +kernel

theorem star0_44_6 :
    starPre t0 D0 levs0 14 0 4 [[0, 1, 2, 2]] = true := by
  decide +kernel

theorem star0_44_h0_0 :
    starSuf t0 D0 levs0 14 0 [0, 1, 2, 3] 2 [[0, 0], [0, 1]] = true := by
  decide +kernel

theorem star0_44_h0_1 :
    starSuf t0 D0 levs0 14 0 [0, 1, 2, 3] 2 [[0, 2]] = true := by
  decide +kernel

end AutoMath.RechtRe8.L
