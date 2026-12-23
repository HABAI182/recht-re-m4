module

public import AutoMath.RechtRe8.LM1S111

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# Diagonal dominance for the shape `111` with 1 marked letters
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core

theorem sdd1_111_0 : ∃ T, checkSDD 9 (coefMat 0 M1_111) T = true := ⟨[[102, 0, 0, 0, 0, 0, 0, 0,
  0], [80, 18, 0, 0, 0, 0, 0, 0, 0], [40, -10, 14, 0, 0, 0, 0, 0, 0], [4, -10, 6, 12, 0, 0, 0, 0,
  0], [-4, 6, -4, 4, 20, 0, 0, 0, 0], [52, -2, 0, -1, -10, 12, 0, 0, 0], [0, 2, 0, -4, 0, 2, 7, 0,
  0], [5, 5, -4, 1, -2, -3, 2, 7, 0], [9, -6, 3, -1, 1, 3, -2, -4, 3]], by decide +kernel⟩

theorem sdd1_111_1 : ∃ T, checkSDD 9 (coefMat 1 M1_111) T = true := ⟨[[36, 0, 0, 0, 0, 0, 0, 0,
  0], [26, 12, 0, 0, 0, 0, 0, 0, 0], [12, 1, 11, 0, 0, 0, 0, 0, 0], [1, -3, 4, 11, 0, 0, 0, 0, 0],
  [-1, 2, -2, 4, 10, 0, 0, 0, 0], [18, -1, 1, -1, -5, 6, 0, 0, 0], [0, 1, -1, -5, 1, 2, 3, 0, 0],
  [1, 1, -3, 1, -1, -1, 1, 5, 0], [2, -3, 2, -1, 0, 1, -1, 0, 5]], by decide +kernel⟩

theorem sdd1_111_2 : ∃ T, checkSDD 9 (coefMat 2 M1_111) T = true := ⟨[[46, 0, 0, 0, 0, 0, 0, 0,
  0], [28, 18, 0, 0, 0, 0, 0, 0, 0], [8, 6, 16, 0, 0, 0, 0, 0, 0], [0, -4, 6, 14, 0, 0, 0, 0, 0],
  [0, 2, -4, 5, 12, 0, 0, 0, 0], [23, -1, 1, -2, -7, 7, 0, 0, 0], [0, 1, -1, -6, 1, 2, 8, 0, 0],
  [0, 0, -5, 1, -1, -2, 3, 7, 0], [1, -4, 2, -1, 0, 2, -3, 3, 7]], by decide +kernel⟩

theorem sdd1_111_3 : ∃ T, checkSDD 9 (coefMat 3 M1_111) T = true := ⟨[[20, 0, 0, 0, 0, 0, 0, 0,
  0], [9, 7, 0, 0, 0, 0, 0, 0, 0], [0, 3, 12, 0, 0, 0, 0, 0, 0], [0, -1, 4, 10, 0, 0, 0, 0, 0],
  [0, 1, -2, 4, 8, 0, 0, 0, 0], [10, 0, 1, -1, -4, 4, 0, 0, 0], [0, 0, -1, -4, 1, 1, 5, 0, 0], [0,
  0, -4, 0, 0, -2, 2, 4, 0], [0, -1, 0, 0, 0, 0, -2, 2, 4]], by decide +kernel⟩

theorem deg1_111 : degLE 4 M1_111 = true := by decide +kernel

end AutoMath.RechtRe8.L
