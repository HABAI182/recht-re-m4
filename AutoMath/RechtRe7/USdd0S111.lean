module

public import AutoMath.RechtRe7.UM0S111

/-!
# Diagonal dominance for the family `0_111`
-/

@[expose] public section

namespace AutoMath.RechtRe7.U

open AutoMath.RechtReL7Core

theorem sdd0_111_0 : ∃ T, checkSDD 1 (coefMat 0 M0_111) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd0_111_1 : ∃ T, checkSDD 1 (coefMat 1 M0_111) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd0_111_2 : ∃ T, checkSDD 1 (coefMat 2 M0_111) T = true := ⟨[[1]], by decide +kernel⟩

theorem deg0_111 : degLE 3 M0_111 = true := by decide +kernel

end AutoMath.RechtRe7.U
