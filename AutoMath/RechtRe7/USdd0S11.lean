module

public import AutoMath.RechtRe7.UM0S11

/-!
# Diagonal dominance for the family `0_11`
-/

@[expose] public section

namespace AutoMath.RechtRe7.U

open AutoMath.RechtReL7Core

theorem sdd0_11_0 : ∃ T, checkSDD 7 (coefMat 0 M0_11) T = true := ⟨[[26, 0, 0, 0, 0, 0, 0], [11,
  5, 0, 0, 0, 0, 0], [0, -2, 4, 0, 0, 0, 0], [12, 1, 0, 4, 0, 0, 0], [13, 1, -5, -4, 3, 0, 0], [3,
  -5, -1, -3, 0, 3, 0], [2, -6, 2, 0, 0, 0, 6]], by decide +kernel⟩

theorem sdd0_11_1 : ∃ T, checkSDD 7 (coefMat 1 M0_11) T = true := ⟨[[25, 0, 0, 0, 0, 0, 0], [12,
  6, 0, 0, 0, 0, 0], [0, 0, 6, 0, 0, 0, 0], [13, 0, 0, 6, 0, 0, 0], [10, -2, -6, -6, 6, 0, 0], [0,
  -6, 0, -4, 0, 6, 0], [0, -4, 4, 0, 0, 0, 6]], by decide +kernel⟩

theorem sdd0_11_2 : ∃ T, checkSDD 7 (coefMat 2 M0_11) T = true := ⟨[[13, 0, 0, 0, 0, 0, 0], [6, 4,
  0, 0, 0, 0, 0], [0, 1, 4, 0, 0, 0, 0], [7, 0, 0, 4, 0, 0, 0], [5, -2, -4, -4, 3, 0, 0], [0, -4,
  -1, -3, 0, 3, 0], [0, -1, 3, 0, 0, 0, 3]], by decide +kernel⟩

theorem sdd0_11_3 : ∃ T, checkSDD 7 (coefMat 3 M0_11) T = true := ⟨[[23, 0, 0, 0, 0, 0, 0], [11,
  7, 0, 0, 0, 0, 0], [0, 3, 6, 0, 0, 0, 0], [11, 0, 0, 7, 0, 0, 0], [8, -4, -6, -6, 6, 0, 0], [0,
  -8, 0, -4, 0, 6, 0], [0, -2, 4, 0, 0, 0, 6]], by decide +kernel⟩

theorem sdd0_11_4 : ∃ T, checkSDD 7 (coefMat 4 M0_11) T = true := ⟨[[35, 0, 0, 0, 0, 0, 0], [18,
  10, 0, 0, 0, 0, 0], [0, 1, 10, 0, 0, 0, 0], [18, 0, -1, 10, 0, 0, 0], [14, -2, -8, -10, 8, 0,
  0], [0, -10, 0, -6, 0, 8, 0], [0, -6, 8, 0, 0, 0, 8]], by decide +kernel⟩

theorem deg0_11 : degLE 5 M0_11 = true := by decide +kernel

end AutoMath.RechtRe7.U
