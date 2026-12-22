module

public import AutoMath.RechtRe7.LKernel
public import AutoMath.RechtRe7.LData

/-!
# The frame identity with 1 marked letters, lengths 3 and 2, part 4
-/

@[expose] public section

namespace AutoMath.RechtRe7.L

open AutoMath.RechtReL7Core

theorem star1_32_4 :
    starAll t1 D1 fams1 11 1 3 (((rgsFrom 5 1).drop (4 * 50)).take 50) = true := by
  decide +kernel

end AutoMath.RechtRe7.L
