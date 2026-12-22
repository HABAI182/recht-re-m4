module

public import AutoMath.RechtRe7.UM1S3

/-!
# Diagonal dominance for the family `1_3`
-/

@[expose] public section

namespace AutoMath.RechtRe7.U

open AutoMath.RechtReL7Core

theorem sdd1_3_0 : ∃ T, checkSDD 1 (coefMat 0 M1_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd1_3_1 : ∃ T, checkSDD 1 (coefMat 1 M1_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd1_3_2 : ∃ T, checkSDD 1 (coefMat 2 M1_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd1_3_3 : ∃ T, checkSDD 1 (coefMat 3 M1_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd1_3_4 : ∃ T, checkSDD 1 (coefMat 4 M1_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd1_3_5 : ∃ T, checkSDD 1 (coefMat 5 M1_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd1_3_6 : ∃ T, checkSDD 1 (coefMat 6 M1_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd1_3_7 : ∃ T, checkSDD 1 (coefMat 7 M1_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd1_3_8 : ∃ T, checkSDD 1 (coefMat 8 M1_3) T = true := ⟨[[1]], by decide +kernel⟩

theorem deg1_3 : degLE 9 M1_3 = true := by decide +kernel

end AutoMath.RechtRe7.U
