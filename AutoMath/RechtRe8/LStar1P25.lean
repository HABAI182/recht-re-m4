module

public import AutoMath.RechtRe8.LKernel1
public import AutoMath.RechtRe8.LLevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 1 marked letters, part 25, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_34_h3_15 :
    starSuf t1 D1 levs1 14 1 [1, 2, 3] 2 [[3, 4]] = true := by
  decide +kernel

theorem star1_34_h3_16 :
    starSuf t1 D1 levs1 14 1 [1, 2, 3] 2 [[4, 0]] = true := by
  decide +kernel

theorem star1_34_h3_17 :
    starSuf t1 D1 levs1 14 1 [1, 2, 3] 2 [[4, 1]] = true := by
  decide +kernel

end AutoMath.RechtRe8.L
