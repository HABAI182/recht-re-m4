module

public import AutoMath.RechtRe8.UKernel0
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 0 marked letters, part 16, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star0_44_h0_20 :
    starSuf t0 D0 levs0 11 0 [0, 1, 2, 3] 2 [[4, 5]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
