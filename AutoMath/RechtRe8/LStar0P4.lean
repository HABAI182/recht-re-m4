module

public import AutoMath.RechtRe8.LKernel0
public import AutoMath.RechtRe8.LLevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 0 marked letters, part 4, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star0_34_h0_4 :
    starSuf t0 D0 levs0 14 0 [0, 1, 2] 2 [[2, 0], [2, 1], [2, 2]] = true := by
  decide +kernel

theorem star0_34_h0_5 :
    starSuf t0 D0 levs0 14 0 [0, 1, 2] 2 [[2, 3]] = true := by
  decide +kernel

theorem star0_34_h0_6 :
    starSuf t0 D0 levs0 14 0 [0, 1, 2] 2 [[3, 0]] = true := by
  decide +kernel

theorem star0_34_h0_7 :
    starSuf t0 D0 levs0 14 0 [0, 1, 2] 2 [[3, 1]] = true := by
  decide +kernel

end AutoMath.RechtRe8.L
