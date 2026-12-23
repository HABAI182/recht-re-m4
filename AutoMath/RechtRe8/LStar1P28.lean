module

public import AutoMath.RechtRe8.LKernel1
public import AutoMath.RechtRe8.LLevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 1 marked letters, part 28, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_42_0 :
    starPre t1 D1 levs1 14 1 2 [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 0, 1,
    2], [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 0, 2], [0, 1, 1, 0], [0, 1, 1, 1], [0, 1, 1, 2], [0, 1,
    2, 0], [0, 1, 2, 1], [0, 1, 2, 2], [0, 1, 2, 3], [1, 0, 0, 0], [1, 0, 0, 1], [1, 0, 0, 2], [1,
    0, 1, 0], [1, 0, 1, 1], [1, 0, 1, 2], [1, 0, 2, 0], [1, 0, 2, 1], [1, 0, 2, 2], [1, 0, 2, 3],
    [1, 1, 0, 0], [1, 1, 0, 1], [1, 1, 0, 2], [1, 1, 1, 0], [1, 1, 1, 1], [1, 1, 1, 2], [1, 1, 2,
    0], [1, 1, 2, 1], [1, 1, 2, 2], [1, 1, 2, 3], [1, 2, 0, 0], [1, 2, 0, 1]] = true := by
  decide +kernel

theorem star1_42_1 :
    starPre t1 D1 levs1 14 1 2 [[1, 2, 0, 2], [1, 2, 0, 3], [1, 2, 1, 0], [1, 2, 1, 1], [1, 2, 1,
    2], [1, 2, 1, 3], [1, 2, 2, 0], [1, 2, 2, 1], [1, 2, 2, 2], [1, 2, 2, 3], [1, 2, 3, 0], [1, 2,
    3, 1], [1, 2, 3, 2], [1, 2, 3, 3], [1, 2, 3, 4]] = true := by
  decide +kernel

end AutoMath.RechtRe8.L
