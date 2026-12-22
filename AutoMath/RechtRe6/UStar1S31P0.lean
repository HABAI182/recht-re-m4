module

public import AutoMath.RechtRe6.UKernel
public import AutoMath.RechtRe6.UData

/-!
# The frame identity with 1 marked letters, lengths 3 and 1, part 0
-/

@[expose] public section

namespace AutoMath.RechtRe6.U

open AutoMath.RechtReL7Core

theorem star1_31_0 :
    starAll t1 D1 fams1 7 1 3 (((rgsFrom 4 1).drop (0 * 50)).take 50) = true := by
  decide +kernel

end AutoMath.RechtRe6.U
