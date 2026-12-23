module

public import AutoMath.RechtRe8.LKernel0
public import AutoMath.RechtRe8.LKernel1
public import AutoMath.RechtRe8.LLevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The word identity, part 3, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem words8_12 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 2, 2]] = true := by
  decide +kernel

theorem words8_13 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 2, 3]] = true := by
  decide +kernel

theorem words9_0 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 0, 0, 0, 0], [0, 0, 0, 0, 1]] = true := by
  decide +kernel

end AutoMath.RechtRe8.L
