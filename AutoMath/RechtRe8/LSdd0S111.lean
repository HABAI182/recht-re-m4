module

public import AutoMath.RechtRe8.LM0S111

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# Diagonal dominance for the shape `111` with 0 marked letters
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core

theorem sdd0_111_0 : ∃ T, checkSDD 5 (coefMat 0 M0_111) T = true := ⟨[[18, 0, 0, 0, 0], [15, 5, 0,
  0, 0], [8, -2, 2, 0, 0], [0, -4, 1, 3, 0], [0, 2, -1, 1, 4]], by decide +kernel⟩

theorem sdd0_111_1 : ∃ T, checkSDD 5 (coefMat 1 M0_111) T = true := ⟨[[7, 0, 0, 0, 0], [5, 4, 0,
  0, 0], [2, 1, 3, 0, 0], [0, -1, 2, 3, 0], [0, 1, -1, 1, 2]], by decide +kernel⟩

theorem sdd0_111_2 : ∃ T, checkSDD 5 (coefMat 2 M0_111) T = true := ⟨[[10, 0, 0, 0, 0], [6, 6, 0,
  0, 0], [1, 2, 5, 0, 0], [0, -1, 2, 2, 0], [0, 1, -1, 1, 3]], by decide +kernel⟩

theorem sdd0_111_3 : ∃ T, checkSDD 5 (coefMat 3 M0_111) T = true := ⟨[[6, 0, 0, 0, 0], [3, 8, 0,
  0, 0], [0, 4, 6, 0, 0], [0, -2, 3, 5, 0], [0, 1, -1, 3, 3]], by decide +kernel⟩

theorem deg0_111 : degLE 4 M0_111 = true := by decide +kernel

end AutoMath.RechtRe8.L
