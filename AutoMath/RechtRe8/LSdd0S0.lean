module

public import AutoMath.RechtRe8.LM0S0

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# Diagonal dominance for the shape `0` with 0 marked letters
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core

theorem sdd0_0_0 : ∃ T, checkSDD 5 (coefMat 0 M0_0) T = true := ⟨[[48, 0, 0, 0, 0], [22, 12, 0, 0,
  0], [-12, 4, 5, 0, 0], [-10, -6, 3, 6, 0], [-1, -3, 0, 3, 1]], by decide +kernel⟩

theorem sdd0_0_1 : ∃ T, checkSDD 5 (coefMat 1 M0_0) T = true := ⟨[[40, 0, 0, 0, 0], [20, 10, 0, 0,
  0], [-10, 2, 8, 0, 0], [-8, -6, 4, 6, 0], [-1, -3, 0, 3, 4]], by decide +kernel⟩

theorem sdd0_0_2 : ∃ T, checkSDD 5 (coefMat 2 M0_0) T = true := ⟨[[26, 0, 0, 0, 0], [13, 7, 0, 0,
  0], [-6, 2, 5, 0, 0], [-6, -4, 3, 2, 0], [-1, -2, 0, 1, 1]], by decide +kernel⟩

theorem sdd0_0_3 : ∃ T, checkSDD 5 (coefMat 3 M0_0) T = true := ⟨[[24, 0, 0, 0, 0], [12, 3, 0, 0,
  0], [-5, 1, 4, 0, 0], [-6, -2, 3, 2, 0], [-1, -1, 0, 1, 1]], by decide +kernel⟩

theorem sdd0_0_4 : ∃ T, checkSDD 5 (coefMat 4 M0_0) T = true := ⟨[[32, 0, 0, 0, 0], [16, 8, 0, 0,
  0], [-6, 2, 6, 0, 0], [-7, -5, 3, 5, 0], [-1, -3, 0, 3, 3]], by decide +kernel⟩

theorem sdd0_0_5 : ∃ T, checkSDD 5 (coefMat 5 M0_0) T = true := ⟨[[32, 0, 0, 0, 0], [16, 6, 0, 0,
  0], [-6, 2, 6, 0, 0], [-7, -4, 3, 5, 0], [-1, -3, 0, 3, 4]], by decide +kernel⟩

theorem deg0_0 : degLE 6 M0_0 = true := by decide +kernel

end AutoMath.RechtRe8.L
