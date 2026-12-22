module

public import AutoMath.RechtRe7.LKernel
public import AutoMath.RechtRe7.LData

/-!
# The frame identity with 1 marked letters, lengths 2 and 2, part 0
-/

@[expose] public section

namespace AutoMath.RechtRe7.L

open AutoMath.RechtReL7Core

theorem star1_22_0 :
    starAll t1 D1 fams1 11 1 2 (((rgsFrom 4 1).drop (0 * 50)).take 50) = true := by
  decide +kernel

end AutoMath.RechtRe7.L
