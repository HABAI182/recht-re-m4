module

public import AutoMath.RechtRe7.LKernel
public import AutoMath.RechtRe7.LData

/-!
# The frame identity with 0 marked letters, lengths 3 and 3, part 0
-/

@[expose] public section

namespace AutoMath.RechtRe7.L

open AutoMath.RechtReL7Core

theorem star0_33_0 :
    starAll t0 D0 fams0 11 0 3 (((rgsFrom 6 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

end AutoMath.RechtRe7.L
