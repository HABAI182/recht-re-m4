module

public import AutoMath.RechtRe7.UM0S3

/-!
# Diagonal dominance for the family `0_3`
-/

@[expose] public section

namespace AutoMath.RechtRe7.U

open AutoMath.RechtReL7Core

theorem sdd0_3_0 : ∃ T, checkSDD 1 (coefMat 0 M0_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd0_3_1 : ∃ T, checkSDD 1 (coefMat 1 M0_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd0_3_2 : ∃ T, checkSDD 1 (coefMat 2 M0_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd0_3_3 : ∃ T, checkSDD 1 (coefMat 3 M0_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd0_3_4 : ∃ T, checkSDD 1 (coefMat 4 M0_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem deg0_3 : degLE 5 M0_3 = true := by decide +kernel

end AutoMath.RechtRe7.U
