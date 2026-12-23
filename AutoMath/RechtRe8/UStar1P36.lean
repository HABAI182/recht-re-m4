module

public import AutoMath.RechtRe8.UKernel1
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 1 marked letters, part 36, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_43_h3_3 :
    starSuf t1 D1 levs1 11 1 [1, 2, 3, 0] 2 [[3]] = true := by
  decide +kernel

theorem star1_43_h3_4 :
    starSuf t1 D1 levs1 11 1 [1, 2, 3, 0] 2 [[4]] = true := by
  decide +kernel

theorem star1_43_h4_0 :
    starSuf t1 D1 levs1 11 1 [1, 2, 3, 4] 2 [[0]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
