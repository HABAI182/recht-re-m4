module

public import AutoMath.RechtRe8.UKernel0
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 0 marked letters, part 3, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star0_34_h0_0 :
    starSuf t0 D0 levs0 11 0 [0, 1, 2] 2 [[0, 0], [0, 1], [0, 2]] = true := by
  decide +kernel

theorem star0_34_h0_1 :
    starSuf t0 D0 levs0 11 0 [0, 1, 2] 2 [[0, 3]] = true := by
  decide +kernel

theorem star0_34_h0_2 :
    starSuf t0 D0 levs0 11 0 [0, 1, 2] 2 [[1, 0], [1, 1], [1, 2]] = true := by
  decide +kernel

theorem star0_34_h0_3 :
    starSuf t0 D0 levs0 11 0 [0, 1, 2] 2 [[1, 3]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
