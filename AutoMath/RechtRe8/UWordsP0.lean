module

public import AutoMath.RechtRe8.UKernel0
public import AutoMath.RechtRe8.UKernel1
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The word identity, part 0, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem words0_0 :
    wordsPre t0 t1 4 8 Q R 0 [[]] = true := by
  decide +kernel

theorem words1_0 :
    wordsPre t0 t1 4 8 Q R 1 [[]] = true := by
  decide +kernel

theorem words2_0 :
    wordsPre t0 t1 4 8 Q R 2 [[]] = true := by
  decide +kernel

theorem words3_0 :
    wordsPre t0 t1 4 8 Q R 3 [[]] = true := by
  decide +kernel

theorem words4_0 :
    wordsPre t0 t1 4 8 Q R 4 [[]] = true := by
  decide +kernel

theorem words5_0 :
    wordsPre t0 t1 4 8 Q R 5 [[]] = true := by
  decide +kernel

theorem words6_0 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 0], [0, 1]] = true := by
  decide +kernel

theorem words7_0 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 0, 0], [0, 0, 1]] = true := by
  decide +kernel

theorem words7_1 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 0]] = true := by
  decide +kernel

theorem words7_2 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 1]] = true := by
  decide +kernel

theorem words7_3 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 1, 2]] = true := by
  decide +kernel

theorem words8_0 :
    wordsPre t0 t1 4 8 Q R 4 [[0, 0, 0, 0], [0, 0, 0, 1]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
