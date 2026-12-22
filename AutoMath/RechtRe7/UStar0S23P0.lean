module

public import AutoMath.RechtRe7.UKernel
public import AutoMath.RechtRe7.UData

/-!
# The frame identity with 0 marked letters, lengths 2 and 3, part 0
-/

@[expose] public section

namespace AutoMath.RechtRe7.U

open AutoMath.RechtReL7Core

theorem star0_23_0 :
    starAll t0 D0 fams0 9 0 2 (((rgsFrom 5 0).drop (0 * 50)).take 50) = true := by
  decide +kernel

end AutoMath.RechtRe7.U
