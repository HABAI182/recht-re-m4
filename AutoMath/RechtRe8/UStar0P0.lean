module

public import AutoMath.RechtRe8.UKernel0
public import AutoMath.RechtRe8.ULevels

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The frame identity with 0 marked letters, part 0, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star0_00_0 :
    starPre t0 D0 levs0 11 0 0 [[]] = true := by
  decide +kernel

theorem star0_01_0 :
    starPre t0 D0 levs0 11 0 1 [[]] = true := by
  decide +kernel

theorem star0_02_0 :
    starPre t0 D0 levs0 11 0 2 [[]] = true := by
  decide +kernel

theorem star0_03_0 :
    starPre t0 D0 levs0 11 0 3 [[]] = true := by
  decide +kernel

theorem star0_04_0 :
    starPre t0 D0 levs0 11 0 4 [[]] = true := by
  decide +kernel

theorem star0_10_0 :
    starPre t0 D0 levs0 11 0 0 [[0]] = true := by
  decide +kernel

theorem star0_11_0 :
    starPre t0 D0 levs0 11 0 1 [[0]] = true := by
  decide +kernel

theorem star0_12_0 :
    starPre t0 D0 levs0 11 0 2 [[0]] = true := by
  decide +kernel

theorem star0_13_0 :
    starPre t0 D0 levs0 11 0 3 [[0]] = true := by
  decide +kernel

theorem star0_14_0 :
    starPre t0 D0 levs0 11 0 4 [[0]] = true := by
  decide +kernel

theorem star0_20_0 :
    starPre t0 D0 levs0 11 0 0 [[0, 0], [0, 1]] = true := by
  decide +kernel

theorem star0_21_0 :
    starPre t0 D0 levs0 11 0 1 [[0, 0], [0, 1]] = true := by
  decide +kernel

theorem star0_22_0 :
    starPre t0 D0 levs0 11 0 2 [[0, 0], [0, 1]] = true := by
  decide +kernel

theorem star0_23_0 :
    starPre t0 D0 levs0 11 0 3 [[0, 0]] = true := by
  decide +kernel

theorem star0_23_h0_0 :
    starSuf t0 D0 levs0 11 0 [0, 1] 2 [[0], [1], [2]] = true := by
  decide +kernel

theorem star0_24_0 :
    starPre t0 D0 levs0 11 0 4 [[0, 0]] = true := by
  decide +kernel

theorem star0_24_h0_0 :
    starSuf t0 D0 levs0 11 0 [0, 1] 2 [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1]] = true := by
  decide +kernel

end AutoMath.RechtRe8.U
