module

public import AutoMath.RechtRe8.LKernel1
public import AutoMath.RechtRe8.LLevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 1 marked letters, part 14, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_34_h0_2 :
    starSuf t1 D1 levs1 14 1 [0, 1, 2] 2 [[1, 0], [1, 1], [1, 2]] = true := by
  decide +kernel

theorem star1_34_h0_3 :
    starSuf t1 D1 levs1 14 1 [0, 1, 2] 2 [[1, 3]] = true := by
  decide +kernel

theorem star1_34_h0_4 :
    starSuf t1 D1 levs1 14 1 [0, 1, 2] 2 [[2, 0], [2, 1], [2, 2]] = true := by
  decide +kernel

theorem star1_34_h0_5 :
    starSuf t1 D1 levs1 14 1 [0, 1, 2] 2 [[2, 3]] = true := by
  decide +kernel

end AutoMath.RechtRe8.L
