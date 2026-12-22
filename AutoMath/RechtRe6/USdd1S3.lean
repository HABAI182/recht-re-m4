module

public import AutoMath.RechtRe6.UM1S3

/-!
# Diagonal dominance for the family `1_3`
-/

@[expose] public section

namespace AutoMath.RechtRe6.U

open AutoMath.RechtReL7Core

theorem sdd1_3_0 : ∃ T, checkSDD 1 (coefMat 0 M1_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd1_3_1 : ∃ T, checkSDD 1 (coefMat 1 M1_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem deg1_3 : degLE 2 M1_3 = true := by decide +kernel

end AutoMath.RechtRe6.U
