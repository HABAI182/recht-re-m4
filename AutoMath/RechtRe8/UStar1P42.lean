module

public import AutoMath.RechtRe8.UKernel1
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 1 marked letters, part 42, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_44_7 :
    starPre t1 D1 levs1 11 1 4 [[1, 0, 0, 2], [1, 0, 1, 0], [1, 0, 1, 1]] = true := by
  decide +kernel

theorem star1_44_8 :
    starPre t1 D1 levs1 11 1 4 [[1, 0, 1, 2]] = true := by
  decide +kernel

theorem star1_44_9 :
    starPre t1 D1 levs1 11 1 4 [[1, 0, 2, 0]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
