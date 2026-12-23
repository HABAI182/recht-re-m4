module

public import AutoMath.RechtRe8.UKernel0
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 0 marked letters, part 12, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star0_44_h0_6 :
    starSuf t0 D0 levs0 11 0 [0, 1, 2, 3] 2 [[1, 3]] = true := by
  decide +kernel

theorem star0_44_h0_7 :
    starSuf t0 D0 levs0 11 0 [0, 1, 2, 3] 2 [[1, 4]] = true := by
  decide +kernel

theorem star0_44_h0_8 :
    starSuf t0 D0 levs0 11 0 [0, 1, 2, 3] 2 [[2, 0]] = true := by
  decide +kernel

theorem star0_44_h0_9 :
    starSuf t0 D0 levs0 11 0 [0, 1, 2, 3] 2 [[2, 1], [2, 2]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
