module

public import AutoMath.RechtRe8.LKernel1
public import AutoMath.RechtRe8.LLevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 1 marked letters, part 1, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_22_0 :
    starPre t1 D1 levs1 14 1 2 [[0, 0], [0, 1], [1, 0], [1, 1], [1, 2]] = true := by
  decide +kernel

theorem star1_23_0 :
    starPre t1 D1 levs1 14 1 3 [[0, 0], [1, 1]] = true := by
  decide +kernel

theorem star1_23_h0_0 :
    starSuf t1 D1 levs1 14 1 [0, 1] 2 [[0], [1], [2]] = true := by
  decide +kernel

theorem star1_23_h1_0 :
    starSuf t1 D1 levs1 14 1 [1, 0] 2 [[0], [1], [2]] = true := by
  decide +kernel

end AutoMath.RechtRe8.L
