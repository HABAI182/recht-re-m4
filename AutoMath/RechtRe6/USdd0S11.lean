module

public import AutoMath.RechtRe6.UM0S11

/-!
# Diagonal dominance for the family `0_11`
-/

@[expose] public section

namespace AutoMath.RechtRe6.U

open AutoMath.RechtReL7Core

theorem sdd0_11_0 : ∃ T, checkSDD 7 (coefMat 0 M0_11) T = true := ⟨[[30, 0, 0, 0, 0, 0, 0], [14,
  6, 0, 0, 0, 0, 0], [1, -2, 5, 0, 0, 0, 0], [16, 0, -1, 4, 0, 0, 0], [10, 2, -4, -4, 4, 0, 0],
  [0, -6, 0, -2, 0, 4, 0], [2, -6, 4, 0, 0, 0, 8]], by decide +kernel⟩

theorem sdd0_11_1 : ∃ T, checkSDD 7 (coefMat 1 M0_11) T = true := ⟨[[17, 0, 0, 0, 0, 0, 0], [8, 4,
  0, 0, 0, 0, 0], [0, -1, 3, 0, 0, 0, 0], [9, 0, 0, 3, 0, 0, 0], [6, 1, -3, -3, 3, 0, 0], [0, -3,
  0, -2, 0, 3, 0], [0, -4, 2, 0, 0, 0, 4]], by decide +kernel⟩

theorem sdd0_11_2 : ∃ T, checkSDD 7 (coefMat 2 M0_11) T = true := ⟨[[17, 0, 0, 0, 0, 0, 0], [9, 4,
  0, 0, 0, 0, 0], [0, 0, 4, 0, 0, 0, 0], [9, 0, 0, 4, 0, 0, 0], [6, 0, -4, -4, 4, 0, 0], [0, -4,
  0, -3, 0, 4, 0], [0, -2, 2, 0, 0, 0, 4]], by decide +kernel⟩

theorem sdd0_11_3 : ∃ T, checkSDD 7 (coefMat 3 M0_11) T = true := ⟨[[17, 0, 0, 0, 0, 0, 0], [8, 5,
  0, 0, 0, 0, 0], [0, 2, 5, 0, 0, 0, 0], [8, 0, 0, 6, 0, 0, 0], [6, -2, -6, -6, 4, 0, 0], [0, -6,
  0, -4, 0, 4, 0], [0, -2, 4, 0, 0, 0, 4]], by decide +kernel⟩

theorem deg0_11 : degLE 4 M0_11 = true := by decide +kernel

end AutoMath.RechtRe6.U
