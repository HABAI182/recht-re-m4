module

public import AutoMath.RechtRe8.LM0S3

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# Diagonal dominance for the shape `3` with 0 marked letters
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core

theorem sdd0_3_0 : ∃ T, checkSDD 5 (coefMat 0 M0_3) T = true := ⟨[[4, 0, 0, 0, 0], [1, 3, 0, 0,
  0], [0, -3, 4, 0, 0], [0, 0, -1, 3, 0], [0, 0, 0, 0, 1]], by decide +kernel⟩

theorem sdd0_3_1 : ∃ T, checkSDD 5 (coefMat 1 M0_3) T = true := ⟨[[4, 0, 0, 0, 0], [1, 3, 0, 0,
  0], [0, -2, 4, 0, 0], [0, 0, -1, 4, 0], [0, 0, 0, 1, 1]], by decide +kernel⟩

theorem sdd0_3_2 : ∃ T, checkSDD 5 (coefMat 2 M0_3) T = true := ⟨[[4, 0, 0, 0, 0], [1, 2, 0, 0,
  0], [0, -1, 4, 0, 0], [0, 0, 0, 3, 0], [0, 0, 1, 1, 2]], by decide +kernel⟩

theorem sdd0_3_3 : ∃ T, checkSDD 5 (coefMat 3 M0_3) T = true := ⟨[[8, 0, 0, 0, 0], [3, 4, 0, 0,
  0], [0, 1, 4, 0, 0], [0, 1, 1, 3, 0], [0, 1, 1, 1, 1]], by decide +kernel⟩

theorem deg0_3 : degLE 4 M0_3 = true := by decide +kernel

end AutoMath.RechtRe8.L
