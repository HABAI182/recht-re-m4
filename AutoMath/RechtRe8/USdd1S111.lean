module

public import AutoMath.RechtRe8.UM1S111

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# Diagonal dominance for the shape `111` with 1 marked letters
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core

theorem sdd1_111_0 : ∃ T, checkSDD 9 (coefMat 0 M1_111) T = true := ⟨[[26, 0, 0, 0, 0, 0, 0, 0,
  0], [14, 5, 0, 0, 0, 0, 0, 0, 0], [5, 0, 5, 0, 0, 0, 0, 0, 0], [2, -2, 2, 6, 0, 0, 0, 0, 0],
  [-1, 1, -1, 2, 5, 0, 0, 0, 0], [13, 0, 0, 0, -2, 3, 0, 0, 0], [0, 0, 0, -2, 0, 1, 4, 0, 0], [1,
  0, -2, 0, 0, -1, 1, 3, 0], [2, -2, 0, 0, 0, 1, -1, 1, 3]], by decide +kernel⟩

theorem sdd1_111_1 : ∃ T, checkSDD 9 (coefMat 1 M1_111) T = true := ⟨[[34, 0, 0, 0, 0, 0, 0, 0,
  0], [16, 12, 0, 0, 0, 0, 0, 0, 0], [3, 2, 12, 0, 0, 0, 0, 0, 0], [1, -3, 4, 11, 0, 0, 0, 0, 0],
  [-1, 2, -2, 4, 9, 0, 0, 0, 0], [17, -1, 1, -1, -5, 6, 0, 0, 0], [0, 1, -1, -4, 1, 1, 7, 0, 0],
  [1, 0, -4, 1, -1, -2, 2, 6, 0], [2, -4, 0, -1, 0, 1, -2, 3, 6]], by decide +kernel⟩

theorem sdd1_111_2 : ∃ T, checkSDD 9 (coefMat 2 M1_111) T = true := ⟨[[60, 0, 0, 0, 0, 0, 0, 0,
  0], [28, 22, 0, 0, 0, 0, 0, 0, 0], [4, 6, 20, 0, 0, 0, 0, 0, 0], [2, -4, 8, 9, 0, 0, 0, 0, 0],
  [0, 4, -4, 3, 7, 0, 0, 0, 0], [29, -1, 1, -1, -4, 9, 0, 0, 0], [0, 2, -2, -4, 1, 2, 5, 0, 0],
  [0, 0, -6, 1, 0, -2, 2, 5, 0], [2, -6, 2, 0, 0, 2, -2, 2, 8]], by decide +kernel⟩

theorem sdd1_111_3 : ∃ T, checkSDD 9 (coefMat 3 M1_111) T = true := ⟨[[38, 0, 0, 0, 0, 0, 0, 0,
  0], [19, 26, 0, 0, 0, 0, 0, 0, 0], [2, 10, 12, 0, 0, 0, 0, 0, 0], [0, -6, 5, 10, 0, 0, 0, 0, 0],
  [0, 4, -3, 4, 16, 0, 0, 0, 0], [19, -1, 1, -1, -9, 9, 0, 0, 0], [0, 2, -1, -4, 2, 2, 5, 0, 0],
  [0, -2, -4, 1, -2, -2, 2, 5, 0], [0, -6, 1, 0, 0, 2, -2, 3, 5]], by decide +kernel⟩

theorem deg1_111 : degLE 4 M1_111 = true := by decide +kernel

end AutoMath.RechtRe8.U
