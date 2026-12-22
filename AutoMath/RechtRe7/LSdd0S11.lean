module

public import AutoMath.RechtRe7.LM0S11

/-!
# Diagonal dominance for the family `0_11`
-/

@[expose] public section

namespace AutoMath.RechtRe7.L

open AutoMath.RechtReL7Core

theorem sdd0_11_0 : ∃ T, checkSDD 7 (coefMat 0 M0_11) T = true := ⟨[[48, 0, 0, 0, 0, 0, 0], [16,
  8, 0, 0, 0, 0, 0], [-6, -4, 7, 0, 0, 0, 0], [13, 2, 4, 6, 0, 0, 0], [42, 0, -12, -6, 4, 0, 0],
  [20, -10, -4, -4, 0, 4, 0], [4, -8, 4, 0, 0, 0, 12]], by decide +kernel⟩

theorem sdd0_11_1 : ∃ T, checkSDD 7 (coefMat 1 M0_11) T = true := ⟨[[21, 0, 0, 0, 0, 0, 0], [8, 6,
  0, 0, 0, 0, 0], [-2, 0, 5, 0, 0, 0, 0], [8, 2, 2, 5, 0, 0, 0], [14, -3, -8, -5, 4, 0, 0], [5,
  -8, -2, -4, 0, 4, 0], [0, -4, 4, 0, 0, 0, 6]], by decide +kernel⟩

theorem sdd0_11_2 : ∃ T, checkSDD 7 (coefMat 2 M0_11) T = true := ⟨[[28, 0, 0, 0, 0, 0, 0], [12,
  8, 0, 0, 0, 0, 0], [-2, 2, 8, 0, 0, 0, 0], [12, 2, 2, 7, 0, 0, 0], [14, -6, -10, -8, 6, 0, 0],
  [4, -10, -2, -6, 0, 6, 0], [0, -4, 6, 0, 0, 0, 6]], by decide +kernel⟩

theorem sdd0_11_3 : ∃ T, checkSDD 7 (coefMat 3 M0_11) T = true := ⟨[[17, 0, 0, 0, 0, 0, 0], [8, 5,
  0, 0, 0, 0, 0], [0, 3, 5, 0, 0, 0, 0], [8, 1, 1, 5, 0, 0, 0], [8, -4, -6, -6, 4, 0, 0], [0, -6,
  0, -4, 0, 4, 0], [0, -2, 4, 0, 0, 0, 4]], by decide +kernel⟩

theorem deg0_11 : degLE 4 M0_11 = true := by decide +kernel

end AutoMath.RechtRe7.L
