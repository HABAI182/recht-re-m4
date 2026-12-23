module

public import AutoMath.RechtRe8.UKernel0
public import AutoMath.RechtRe8.UKernel1
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The word identity, part 10, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem words9_27 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 1, 1, 0]] = true := by
  decide +kernel

theorem words9_28 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 1, 1, 1]] = true := by
  decide +kernel

theorem words9_29 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 1, 1, 2]] = true := by
  decide +kernel

theorem words9_30 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 1, 2, 0]] = true := by
  decide +kernel

theorem words9_31 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 1, 2, 1]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
