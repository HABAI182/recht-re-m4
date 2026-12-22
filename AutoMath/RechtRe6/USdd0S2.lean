module

public import AutoMath.RechtRe6.UM0S2

/-!
# Diagonal dominance for the family `0_2`
-/

@[expose] public section

namespace AutoMath.RechtRe6.U

open AutoMath.RechtReL7Core

theorem sdd0_2_0 : ∃ T, checkSDD 7 (coefMat 0 M0_2) T = true := ⟨[[32, 0, 0, 0, 0, 0, 0], [15, 15,
  0, 0, 0, 0, 0], [2, -12, 9, 0, 0, 0, 0], [18, 0, -5, 10, 0, 0, 0], [8, 12, -2, -8, 10, 0, 0],
  [-2, -14, 6, -6, -2, 10, 0], [-2, -3, -7, 3, -2, -2, 8]], by decide +kernel⟩

theorem sdd0_2_1 : ∃ T, checkSDD 7 (coefMat 1 M0_2) T = true := ⟨[[11, 0, 0, 0, 0, 0, 0], [5, 4,
  0, 0, 0, 0, 0], [1, -3, 3, 0, 0, 0, 0], [6, 0, -1, 4, 0, 0, 0], [3, 3, -1, -3, 3, 0, 0], [0, -4,
  1, -2, -1, 3, 0], [-1, -1, -2, 1, 0, 0, 3]], by decide +kernel⟩

theorem sdd0_2_2 : ∃ T, checkSDD 7 (coefMat 2 M0_2) T = true := ⟨[[14, 0, 0, 0, 0, 0, 0], [7, 5,
  0, 0, 0, 0, 0], [0, -2, 4, 0, 0, 0, 0], [7, 0, -1, 4, 0, 0, 0], [5, 3, -3, -4, 4, 0, 0], [0, -4,
  1, -3, 0, 4, 0], [-1, -2, -3, 0, 0, 0, 4]], by decide +kernel⟩

theorem sdd0_2_3 : ∃ T, checkSDD 7 (coefMat 3 M0_2) T = true := ⟨[[18, 0, 0, 0, 0, 0, 0], [9, 5,
  0, 0, 0, 0, 0], [0, -1, 5, 0, 0, 0, 0], [9, -1, -1, 4, 0, 0, 0], [6, 3, -4, -4, 4, 0, 0], [0,
  -4, 0, -2, 0, 4, 0], [0, -2, -4, 0, 0, 0, 4]], by decide +kernel⟩

theorem deg0_2 : degLE 4 M0_2 = true := by decide +kernel

end AutoMath.RechtRe6.U
