module

public import AutoMath.RechtRe8.UKernel1
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 1 marked letters, part 0, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_00_0 :
    starPre t1 D1 levs1 11 1 0 [[]] = true := by
  decide +kernel

theorem star1_01_0 :
    starPre t1 D1 levs1 11 1 1 [[]] = true := by
  decide +kernel

theorem star1_02_0 :
    starPre t1 D1 levs1 11 1 2 [[]] = true := by
  decide +kernel

theorem star1_03_0 :
    starPre t1 D1 levs1 11 1 3 [[]] = true := by
  decide +kernel

theorem star1_04_0 :
    starPre t1 D1 levs1 11 1 4 [[]] = true := by
  decide +kernel

theorem star1_10_0 :
    starPre t1 D1 levs1 11 1 0 [[0], [1]] = true := by
  decide +kernel

theorem star1_11_0 :
    starPre t1 D1 levs1 11 1 1 [[0], [1]] = true := by
  decide +kernel

theorem star1_12_0 :
    starPre t1 D1 levs1 11 1 2 [[0], [1]] = true := by
  decide +kernel

theorem star1_13_0 :
    starPre t1 D1 levs1 11 1 3 [[0], [1]] = true := by
  decide +kernel

theorem star1_14_0 :
    starPre t1 D1 levs1 11 1 4 [[0]] = true := by
  decide +kernel

theorem star1_14_1 :
    starPre t1 D1 levs1 11 1 4 [[1]] = true := by
  decide +kernel

theorem star1_20_0 :
    starPre t1 D1 levs1 11 1 0 [[0, 0], [0, 1], [1, 0], [1, 1], [1, 2]] = true := by
  decide +kernel

theorem star1_21_0 :
    starPre t1 D1 levs1 11 1 1 [[0, 0], [0, 1], [1, 0], [1, 1], [1, 2]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
