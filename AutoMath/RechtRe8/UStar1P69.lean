module

public import AutoMath.RechtRe8.UKernel1
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 1 marked letters, part 69, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_44_h2_14 :
    starSuf t1 D1 levs1 11 1 [1, 2, 0, 3] 2 [[3, 2], [3, 3]] = true := by
  decide +kernel

theorem star1_44_h2_15 :
    starSuf t1 D1 levs1 11 1 [1, 2, 0, 3] 2 [[3, 4]] = true := by
  decide +kernel

theorem star1_44_h2_16 :
    starSuf t1 D1 levs1 11 1 [1, 2, 0, 3] 2 [[4, 0]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
