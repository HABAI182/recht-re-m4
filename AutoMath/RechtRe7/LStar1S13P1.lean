module

public import AutoMath.RechtRe7.LKernel
public import AutoMath.RechtRe7.LData

/-!
# The frame identity with 1 marked letters, lengths 1 and 3, part 1
-/

@[expose] public section

namespace AutoMath.RechtRe7.L

open AutoMath.RechtReL7Core

theorem star1_13_1 :
    starAll t1 D1 fams1 11 1 1 (((rgsFrom 4 1).drop (1 * 50)).take 50) = true := by
  decide +kernel

end AutoMath.RechtRe7.L
