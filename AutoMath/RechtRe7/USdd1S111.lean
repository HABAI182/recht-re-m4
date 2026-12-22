module

public import AutoMath.RechtRe7.UM1S111

/-!
# Diagonal dominance for the family `1_111`
-/

@[expose] public section

namespace AutoMath.RechtRe7.U

open AutoMath.RechtReL7Core

theorem sdd1_111_0 : ∃ T, checkSDD 1 (coefMat 0 M1_111) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd1_111_1 : ∃ T, checkSDD 1 (coefMat 1 M1_111) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd1_111_2 : ∃ T, checkSDD 1 (coefMat 2 M1_111) T = true := ⟨[[1]], by decide +kernel⟩

theorem deg1_111 : degLE 3 M1_111 = true := by decide +kernel

end AutoMath.RechtRe7.U
