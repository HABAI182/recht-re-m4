module

public import AutoMath.RechtRe8.LKernel1
public import AutoMath.RechtRe8.LLevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 1 marked letters, part 87, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_44_h4_24 :
    starSuf t1 D1 levs1 14 1 [1, 2, 3, 4] 2 [[4, 5]] = true := by
  decide +kernel

theorem star1_44_h4_25 :
    starSuf t1 D1 levs1 14 1 [1, 2, 3, 4] 2 [[5, 0]] = true := by
  decide +kernel

end AutoMath.RechtRe8.L
