module

public import AutoMath.RechtRe8.LKernel1
public import AutoMath.RechtRe8.LLevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 1 marked letters, part 11, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_33_h3_3 :
    starSuf t1 D1 levs1 14 1 [1, 2, 3] 2 [[3]] = true := by
  decide +kernel

theorem star1_33_h3_4 :
    starSuf t1 D1 levs1 14 1 [1, 2, 3] 2 [[4]] = true := by
  decide +kernel

theorem star1_34_0 :
    starPre t1 D1 levs1 14 1 4 [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [1, 0, 0]] = true := by
  decide +kernel

end AutoMath.RechtRe8.L
