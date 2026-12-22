module

public import AutoMath.RechtRe7.LKernel
public import AutoMath.RechtRe7.LData

/-!
# The frame identity with 0 marked letters, short words
-/

@[expose] public section

namespace AutoMath.RechtRe7.L

open AutoMath.RechtReL7Core

theorem star0_00_0 :
    starAll t0 D0 fams0 11 0 0 (((rgsFrom 0 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star0_01_0 :
    starAll t0 D0 fams0 11 0 0 (((rgsFrom 1 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star0_02_0 :
    starAll t0 D0 fams0 11 0 0 (((rgsFrom 2 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star0_03_0 :
    starAll t0 D0 fams0 11 0 0 (((rgsFrom 3 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star0_10_0 :
    starAll t0 D0 fams0 11 0 1 (((rgsFrom 1 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star0_11_0 :
    starAll t0 D0 fams0 11 0 1 (((rgsFrom 2 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star0_12_0 :
    starAll t0 D0 fams0 11 0 1 (((rgsFrom 3 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star0_13_0 :
    starAll t0 D0 fams0 11 0 1 (((rgsFrom 4 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star0_20_0 :
    starAll t0 D0 fams0 11 0 2 (((rgsFrom 2 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star0_21_0 :
    starAll t0 D0 fams0 11 0 2 (((rgsFrom 3 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star0_22_0 :
    starAll t0 D0 fams0 11 0 2 (((rgsFrom 4 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star0_30_0 :
    starAll t0 D0 fams0 11 0 3 (((rgsFrom 3 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star0_31_0 :
    starAll t0 D0 fams0 11 0 3 (((rgsFrom 4 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

end AutoMath.RechtRe7.L
