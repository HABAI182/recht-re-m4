module

public import AutoMath.RechtRe6.LM1S111

/-!
# Diagonal dominance for the family `1_111`
-/

@[expose] public section

namespace AutoMath.RechtRe6.L

open AutoMath.RechtReL7Core

theorem sdd1_111_0 : ∃ T, checkSDD 1 (coefMat 0 M1_111) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd1_111_1 : ∃ T, checkSDD 1 (coefMat 1 M1_111) T = true := ⟨[[1]], by decide +kernel⟩

theorem deg1_111 : degLE 2 M1_111 = true := by decide +kernel

end AutoMath.RechtRe6.L
