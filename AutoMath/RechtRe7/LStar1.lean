module

public import AutoMath.RechtRe7.LKernel
public import AutoMath.RechtRe7.LData

/-!
# The frame identity with 1 marked letters, short words
-/

@[expose] public section

namespace AutoMath.RechtRe7.L

open AutoMath.RechtReL7Core

theorem star1_00_0 :
    starAll t1 D1 fams1 11 1 0 (((rgsFrom 0 1).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star1_01_0 :
    starAll t1 D1 fams1 11 1 0 (((rgsFrom 1 1).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star1_02_0 :
    starAll t1 D1 fams1 11 1 0 (((rgsFrom 2 1).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star1_03_0 :
    starAll t1 D1 fams1 11 1 0 (((rgsFrom 3 1).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star1_10_0 :
    starAll t1 D1 fams1 11 1 1 (((rgsFrom 1 1).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star1_11_0 :
    starAll t1 D1 fams1 11 1 1 (((rgsFrom 2 1).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star1_12_0 :
    starAll t1 D1 fams1 11 1 1 (((rgsFrom 3 1).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star1_20_0 :
    starAll t1 D1 fams1 11 1 2 (((rgsFrom 2 1).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star1_21_0 :
    starAll t1 D1 fams1 11 1 2 (((rgsFrom 3 1).drop (0 * 50)).take 50) = true := by
  decide +kernel

theorem star1_30_0 :
    starAll t1 D1 fams1 11 1 3 (((rgsFrom 3 1).drop (0 * 50)).take 50) = true := by
  decide +kernel

end AutoMath.RechtRe7.L
