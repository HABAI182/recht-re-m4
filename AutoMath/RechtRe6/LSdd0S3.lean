module

public import AutoMath.RechtRe6.LM0S3

/-!
# Diagonal dominance for the family `0_3`
-/

@[expose] public section

namespace AutoMath.RechtRe6.L

open AutoMath.RechtReL7Core

theorem sdd0_3_0 : ∃ T, checkSDD 1 (coefMat 0 M0_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd0_3_1 : ∃ T, checkSDD 1 (coefMat 1 M0_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem deg0_3 : degLE 2 M0_3 = true := by decide +kernel

end AutoMath.RechtRe6.L
