module

public import AutoMath.RechtRe7.LM0S2

/-!
# Diagonal dominance for the family `0_2`
-/

@[expose] public section

namespace AutoMath.RechtRe7.L

open AutoMath.RechtReL7Core

theorem sdd0_2_0 : ∃ T, checkSDD 7 (coefMat 0 M0_2) T = true := ⟨[[15, 0, 0, 0, 0, 0, 0], [7, 10,
  0, 0, 0, 0, 0], [1, -10, 4, 0, 0, 0, 0], [8, 0, -2, 4, 0, 0, 0], [4, 10, -2, -3, 4, 0, 0], [-1,
  -10, 2, -2, -1, 4, 0], [-1, 0, -3, 1, -1, -1, 3]], by decide +kernel⟩

theorem sdd0_2_1 : ∃ T, checkSDD 7 (coefMat 1 M0_2) T = true := ⟨[[13, 0, 0, 0, 0, 0, 0], [7, 6,
  0, 0, 0, 0, 0], [0, -4, 4, 0, 0, 0, 0], [7, 0, -1, 4, 0, 0, 0], [4, 5, -2, -3, 4, 0, 0], [-1,
  -5, 1, -2, -1, 4, 0], [-1, -1, -3, 1, 0, 0, 3]], by decide +kernel⟩

theorem sdd0_2_2 : ∃ T, checkSDD 7 (coefMat 2 M0_2) T = true := ⟨[[22, 0, 0, 0, 0, 0, 0], [11, 7,
  0, 0, 0, 0, 0], [0, -4, 6, 0, 0, 0, 0], [12, 0, -2, 6, 0, 0, 0], [8, 4, -4, -6, 6, 0, 0], [0,
  -6, 2, -4, 0, 6, 0], [0, -2, -4, 0, 0, 0, 6]], by decide +kernel⟩

theorem sdd0_2_3 : ∃ T, checkSDD 7 (coefMat 3 M0_2) T = true := ⟨[[18, 0, 0, 0, 0, 0, 0], [9, 5,
  0, 0, 0, 0, 0], [0, -1, 4, 0, 0, 0, 0], [9, 0, 0, 5, 0, 0, 0], [8, 2, -4, -4, 4, 0, 0], [0, -4,
  0, -4, 0, 4, 0], [0, -2, -2, 0, 0, 0, 4]], by decide +kernel⟩

theorem deg0_2 : degLE 4 M0_2 = true := by decide +kernel

end AutoMath.RechtRe7.L
