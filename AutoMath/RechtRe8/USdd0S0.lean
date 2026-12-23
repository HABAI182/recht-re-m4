module

public import AutoMath.RechtRe8.UM0S0

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# Diagonal dominance for the shape `0` with 0 marked letters
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core

theorem sdd0_0_0 : ∃ T, checkSDD 5 (coefMat 0 M0_0) T = true := ⟨[[32, 0, 0, 0, 0], [14, 8, 0, 0,
  0], [-10, 4, 8, 0, 0], [-4, -2, 4, 4, 0], [3, -1, -3, 2, 3]], by decide +kernel⟩

theorem sdd0_0_1 : ∃ T, checkSDD 5 (coefMat 1 M0_0) T = true := ⟨[[32, 0, 0, 0, 0], [12, 8, 0, 0,
  0], [-10, 4, 8, 0, 0], [-4, -2, 4, 4, 0], [3, -2, -3, 2, 4]], by decide +kernel⟩

theorem sdd0_0_2 : ∃ T, checkSDD 5 (coefMat 2 M0_0) T = true := ⟨[[22, 0, 0, 0, 0], [9, 6, 0, 0,
  0], [-7, 3, 3, 0, 0], [-3, -2, 1, 4, 0], [2, -1, -1, 1, 3]], by decide +kernel⟩

theorem sdd0_0_3 : ∃ T, checkSDD 5 (coefMat 3 M0_0) T = true := ⟨[[14, 0, 0, 0, 0], [6, 4, 0, 0,
  0], [-4, 2, 4, 0, 0], [-2, -1, 2, 2, 0], [1, -1, -2, 1, 2]], by decide +kernel⟩

theorem sdd0_0_4 : ∃ T, checkSDD 5 (coefMat 4 M0_0) T = true := ⟨[[24, 0, 0, 0, 0], [10, 6, 0, 0,
  0], [-6, 2, 6, 0, 0], [-3, -2, 3, 2, 0], [2, -1, -2, 1, 1]], by decide +kernel⟩

theorem sdd0_0_5 : ∃ T, checkSDD 5 (coefMat 5 M0_0) T = true := ⟨[[26, 0, 0, 0, 0], [11, 6, 0, 0,
  0], [-6, 3, 6, 0, 0], [-3, -2, 3, 4, 0], [2, -1, -2, 1, 4]], by decide +kernel⟩

theorem sdd0_0_6 : ∃ T, checkSDD 5 (coefMat 6 M0_0) T = true := ⟨[[22, 0, 0, 0, 0], [10, 5, 0, 0,
  0], [-5, 2, 5, 0, 0], [-3, -2, 2, 3, 0], [1, -1, -2, 1, 3]], by decide +kernel⟩

theorem sdd0_0_7 : ∃ T, checkSDD 5 (coefMat 7 M0_0) T = true := ⟨[[26, 0, 0, 0, 0], [12, 4, 0, 0,
  0], [-6, 2, 4, 0, 0], [-4, -2, 2, 3, 0], [1, -1, -1, 1, 3]], by decide +kernel⟩

theorem sdd0_0_8 : ∃ T, checkSDD 5 (coefMat 8 M0_0) T = true := ⟨[[40, 0, 0, 0, 0], [19, 5, 0, 0,
  0], [-8, 2, 5, 0, 0], [-7, -2, 3, 3, 0], [0, -1, -1, 1, 1]], by decide +kernel⟩

theorem sdd0_0_9 : ∃ T, checkSDD 5 (coefMat 9 M0_0) T = true := ⟨[[50, 0, 0, 0, 0], [25, 5, 0, 0,
  0], [-9, 2, 5, 0, 0], [-9, -2, 3, 3, 0], [0, -1, -1, 1, 1]], by decide +kernel⟩

theorem sdd0_0_10 : ∃ T, checkSDD 5 (coefMat 10 M0_0) T = true := ⟨[[32, 0, 0, 0, 0], [16, 5, 0,
  0, 0], [-6, 2, 5, 0, 0], [-6, -2, 3, 3, 0], [-1, -1, -1, 1, 3]], by decide +kernel⟩

theorem sdd0_0_11 : ∃ T, checkSDD 5 (coefMat 11 M0_0) T = true := ⟨[[18, 0, 0, 0, 0], [8, 5, 0, 0,
  0], [-3, 2, 4, 0, 0], [-3, -2, 3, 3, 0], [0, -1, -1, 1, 3]], by decide +kernel⟩

theorem deg0_0 : degLE 12 M0_0 = true := by decide +kernel

end AutoMath.RechtRe8.U
