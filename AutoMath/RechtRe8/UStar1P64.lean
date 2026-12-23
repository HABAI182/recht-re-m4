module

public import AutoMath.RechtRe8.UKernel1
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 1 marked letters, part 64, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_44_h1_17 :
    starSuf t1 D1 levs1 11 1 [1, 0, 2, 3] 2 [[4, 1]] = true := by
  decide +kernel

theorem star1_44_h1_18 :
    starSuf t1 D1 levs1 11 1 [1, 0, 2, 3] 2 [[4, 2]] = true := by
  decide +kernel

theorem star1_44_h1_19 :
    starSuf t1 D1 levs1 11 1 [1, 0, 2, 3] 2 [[4, 3], [4, 4]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
