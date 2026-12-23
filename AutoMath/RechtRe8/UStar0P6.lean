module

public import AutoMath.RechtRe8.UKernel0
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 0 marked letters, part 6, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star0_43_0 :
    starPre t0 D0 levs0 11 0 3 [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 0, 1,
    2], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 0, 2], [0, 1, 1, 0], [0, 1, 1, 1], [0, 1, 1, 2], [0, 1,
    2, 0], [0, 1, 2, 1]] = true := by
  decide +kernel

theorem star0_43_1 :
    starPre t0 D0 levs0 11 0 3 [[0, 1, 2, 2]] = true := by
  decide +kernel

theorem star0_43_h0_0 :
    starSuf t0 D0 levs0 11 0 [0, 1, 2, 3] 2 [[0]] = true := by
  decide +kernel

theorem star0_43_h0_1 :
    starSuf t0 D0 levs0 11 0 [0, 1, 2, 3] 2 [[1]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
