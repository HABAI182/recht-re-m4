module

public import AutoMath.RechtRe6.LM0S11

/-!
# Diagonal dominance for the family `0_11`
-/

@[expose] public section

namespace AutoMath.RechtRe6.L

open AutoMath.RechtReL7Core

theorem sdd0_11_0 : ∃ T, checkSDD 7 (coefMat 0 M0_11) T = true := ⟨[[86, 0, 0, 0, 0, 0, 0], [29,
  13, 0, 0, 0, 0, 0], [-8, -11, 6, 0, 0, 0, 0], [27, 1, 2, 4, 0, 0, 0], [67, 10, -10, -5, 4, 0,
  0], [30, -14, -3, -4, 0, 4, 0], [8, -16, 8, 0, 0, 0, 24]], by decide +kernel⟩

theorem sdd0_11_1 : ∃ T, checkSDD 7 (coefMat 1 M0_11) T = true := ⟨[[32, 0, 0, 0, 0, 0, 0], [12,
  8, 0, 0, 0, 0, 0], [-2, -1, 8, 0, 0, 0, 0], [13, 2, 2, 7, 0, 0, 0], [20, -2, -10, -8, 6, 0, 0],
  [8, -10, -2, -6, 0, 6, 0], [0, -8, 4, 0, 0, 0, 8]], by decide +kernel⟩

theorem sdd0_11_2 : ∃ T, checkSDD 7 (coefMat 2 M0_11) T = true := ⟨[[16, 0, 0, 0, 0, 0, 0], [7, 5,
  0, 0, 0, 0, 0], [-1, 1, 5, 0, 0, 0, 0], [7, 1, 1, 4, 0, 0, 0], [9, -3, -6, -5, 4, 0, 0], [2, -6,
  -1, -4, 0, 4, 0], [0, -2, 4, 0, 0, 0, 4]], by decide +kernel⟩

theorem sdd0_11_3 : ∃ T, checkSDD 7 (coefMat 3 M0_11) T = true := ⟨[[17, 0, 0, 0, 0, 0, 0], [8, 6,
  0, 0, 0, 0, 0], [0, 4, 5, 0, 0, 0, 0], [9, 1, 1, 5, 0, 0, 0], [8, -6, -6, -6, 4, 0, 0], [0, -8,
  0, -4, 0, 4, 0], [0, -2, 4, 0, 0, 0, 4]], by decide +kernel⟩

theorem deg0_11 : degLE 4 M0_11 = true := by decide +kernel

end AutoMath.RechtRe6.L
