module

public import AutoMath.RechtRe8.LKernel0
public import AutoMath.RechtRe8.LKernel1
public import AutoMath.RechtRe8.LLevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The word identity, part 2, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem words8_8 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 1, 1]] = true := by
  decide +kernel

theorem words8_9 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 1, 2]] = true := by
  decide +kernel

theorem words8_10 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 2, 0]] = true := by
  decide +kernel

theorem words8_11 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 2, 1]] = true := by
  decide +kernel

end AutoMath.RechtRe8.L
