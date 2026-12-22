module

public import AutoMath.RechtRe6.UM1S21

/-!
# Diagonal dominance for the family `1_21`
-/

@[expose] public section

namespace AutoMath.RechtRe6.U

open AutoMath.RechtReL7Core

theorem sdd1_21_0 : ∃ T, checkSDD 2 (coefMat 0 M1_21) T = true := ⟨[[4, 0], [3, 2]], by
  decide +kernel⟩

theorem sdd1_21_1 : ∃ T, checkSDD 2 (coefMat 1 M1_21) T = true := ⟨[[3, 0], [1, 2]], by
  decide +kernel⟩

theorem deg1_21 : degLE 2 M1_21 = true := by decide +kernel

end AutoMath.RechtRe6.U
