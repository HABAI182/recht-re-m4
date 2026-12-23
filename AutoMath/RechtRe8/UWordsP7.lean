module

public import AutoMath.RechtRe8.UKernel0
public import AutoMath.RechtRe8.UKernel1
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The word identity, part 7, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem words9_16 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 0, 0, 2]] = true := by
  decide +kernel

theorem words9_17 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 0, 1, 0]] = true := by
  decide +kernel

theorem words9_18 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 0, 1, 1]] = true := by
  decide +kernel

theorem words9_19 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 0, 1, 2]] = true := by
  decide +kernel

theorem words9_20 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 0, 2, 0]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
