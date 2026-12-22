module

public import AutoMath.RechtRe6.UKernel
public import AutoMath.RechtRe6.UData

/-!
# The frame identity with 0 marked letters, lengths 2 and 3, part 1
-/

@[expose] public section

namespace AutoMath.RechtRe6.U

open AutoMath.RechtReL7Core

theorem star0_23_1 :
    starAll t0 D0 fams0 7 0 2 (((rgsFrom 5 0).drop (1 * 50)).take 50) = true := by
  decide +kernel

end AutoMath.RechtRe6.U
