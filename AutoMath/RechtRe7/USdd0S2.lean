module

public import AutoMath.RechtRe7.UM0S2

/-!
# Diagonal dominance for the family `0_2`
-/

@[expose] public section

namespace AutoMath.RechtRe7.U

open AutoMath.RechtReL7Core

theorem sdd0_2_0 : ∃ T, checkSDD 7 (coefMat 0 M0_2) T = true := ⟨[[13, 0, 0, 0, 0, 0, 0], [7, 7,
  0, 0, 0, 0, 0], [1, -6, 4, 0, 0, 0, 0], [8, 0, -2, 4, 0, 0, 0], [4, 6, -1, -2, 4, 0, 0], [-2,
  -6, 2, -2, -1, 4, 0], [-1, -1, -3, 1, -1, -1, 3]], by decide +kernel⟩

theorem sdd0_2_1 : ∃ T, checkSDD 7 (coefMat 1 M0_2) T = true := ⟨[[20, 0, 0, 0, 0, 0, 0], [10, 7,
  0, 0, 0, 0, 0], [1, -4, 6, 0, 0, 0, 0], [11, -1, -2, 5, 0, 0, 0], [6, 6, -2, -4, 6, 0, 0], [-2,
  -6, 2, -2, -2, 6, 0], [-2, -2, -4, 2, 0, 0, 4]], by decide +kernel⟩

theorem sdd0_2_2 : ∃ T, checkSDD 7 (coefMat 2 M0_2) T = true := ⟨[[14, 0, 0, 0, 0, 0, 0], [7, 3,
  0, 0, 0, 0, 0], [0, -1, 4, 0, 0, 0, 0], [7, -1, -1, 3, 0, 0, 0], [5, 2, -3, -2, 3, 0, 0], [0,
  -2, 1, -1, 0, 3, 0], [0, -1, -2, 1, 0, 0, 3]], by decide +kernel⟩

theorem sdd0_2_3 : ∃ T, checkSDD 7 (coefMat 3 M0_2) T = true := ⟨[[26, 0, 0, 0, 0, 0, 0], [13, 6,
  0, 0, 0, 0, 0], [0, -1, 7, 0, 0, 0, 0], [14, -2, -1, 5, 0, 0, 0], [10, 4, -6, -4, 6, 0, 0], [0,
  -4, 2, -2, 0, 6, 0], [0, -2, -4, 0, 0, 0, 6]], by decide +kernel⟩

theorem sdd0_2_4 : ∃ T, checkSDD 7 (coefMat 4 M0_2) T = true := ⟨[[16, 0, 0, 0, 0, 0, 0], [8, 5,
  0, 0, 0, 0, 0], [0, -2, 5, 0, 0, 0, 0], [8, 1, 0, 5, 0, 0, 0], [6, 0, -4, -6, 4, 0, 0], [0, -6,
  0, -4, 0, 4, 0], [0, -4, -4, 0, 0, 0, 4]], by decide +kernel⟩

theorem deg0_2 : degLE 5 M0_2 = true := by decide +kernel

end AutoMath.RechtRe7.U
