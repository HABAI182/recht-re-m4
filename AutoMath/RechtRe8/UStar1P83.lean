module

public import AutoMath.RechtRe8.UKernel1
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 1 marked letters, part 83, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_44_h4_14 :
    starSuf t1 D1 levs1 11 1 [1, 2, 3, 4] 2 [[2, 5]] = true := by
  decide +kernel

theorem star1_44_h4_15 :
    starSuf t1 D1 levs1 11 1 [1, 2, 3, 4] 2 [[3, 0]] = true := by
  decide +kernel

theorem star1_44_h4_16 :
    starSuf t1 D1 levs1 11 1 [1, 2, 3, 4] 2 [[3, 1]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
