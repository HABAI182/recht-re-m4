module

public import AutoMath.RechtRe6.UKernel
public import AutoMath.RechtRe6.UData

/-!
# The frame identity with 0 marked letters, lengths 3 and 3, part 3
-/

@[expose] public section

namespace AutoMath.RechtRe6.U

open AutoMath.RechtReL7Core

theorem star0_33_3 :
    starAll t0 D0 fams0 7 0 3 (((rgsFrom 6 0).drop (3 * 50)).take 50) = true := by
  decide +kernel

end AutoMath.RechtRe6.U
