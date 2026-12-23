module

public import AutoMath.RechtRe8.UKernel1
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 1 marked letters, part 47, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_44_19 :
    starPre t1 D1 levs1 11 1 4 [[1, 2, 0, 1]] = true := by
  decide +kernel

theorem star1_44_20 :
    starPre t1 D1 levs1 11 1 4 [[1, 2, 0, 2]] = true := by
  decide +kernel

theorem star1_44_21 :
    starPre t1 D1 levs1 11 1 4 [[1, 2, 1, 0]] = true := by
  decide +kernel

theorem star1_44_22 :
    starPre t1 D1 levs1 11 1 4 [[1, 2, 1, 1]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
