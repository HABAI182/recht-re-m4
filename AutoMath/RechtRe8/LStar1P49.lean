module

public import AutoMath.RechtRe8.LKernel1
public import AutoMath.RechtRe8.LLevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 1 marked letters, part 49, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_44_25 :
    starPre t1 D1 levs1 14 1 4 [[1, 2, 2, 0]] = true := by
  decide +kernel

theorem star1_44_26 :
    starPre t1 D1 levs1 14 1 4 [[1, 2, 2, 1]] = true := by
  decide +kernel

theorem star1_44_27 :
    starPre t1 D1 levs1 14 1 4 [[1, 2, 2, 2]] = true := by
  decide +kernel

end AutoMath.RechtRe8.L
