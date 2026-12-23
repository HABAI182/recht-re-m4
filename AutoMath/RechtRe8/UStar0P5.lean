module

public import AutoMath.RechtRe8.UKernel0
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 0 marked letters, part 5, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star0_34_h0_8 :
    starSuf t0 D0 levs0 11 0 [0, 1, 2] 2 [[3, 2], [3, 3]] = true := by
  decide +kernel

theorem star0_34_h0_9 :
    starSuf t0 D0 levs0 11 0 [0, 1, 2] 2 [[3, 4]] = true := by
  decide +kernel

theorem star0_40_0 :
    starPre t0 D0 levs0 11 0 0 [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 0, 1,
    2], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 0, 2], [0, 1, 1, 0], [0, 1, 1, 1], [0, 1, 1, 2], [0, 1,
    2, 0], [0, 1, 2, 1], [0, 1, 2, 2], [0, 1, 2, 3]] = true := by
  decide +kernel

theorem star0_41_0 :
    starPre t0 D0 levs0 11 0 1 [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 0, 1,
    2], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 0, 2], [0, 1, 1, 0], [0, 1, 1, 1], [0, 1, 1, 2], [0, 1,
    2, 0], [0, 1, 2, 1], [0, 1, 2, 2], [0, 1, 2, 3]] = true := by
  decide +kernel

theorem star0_42_0 :
    starPre t0 D0 levs0 11 0 2 [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 0, 1,
    2], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 0, 2], [0, 1, 1, 0], [0, 1, 1, 1], [0, 1, 1, 2], [0, 1,
    2, 0], [0, 1, 2, 1], [0, 1, 2, 2], [0, 1, 2, 3]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
