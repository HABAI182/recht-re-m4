module

public import AutoMath.RechtRe8.UM1S31

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# Diagonal dominance for the shape `31` with 1 marked letters
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core

theorem sdd1_31_0 : ∃ T, checkSDD 3 (coefMat 0 M1_31) T = true := ⟨[[1, 0, 0], [0, 1, 0], [0, 0,
  1]], by decide +kernel⟩

theorem sdd1_31_1 : ∃ T, checkSDD 3 (coefMat 1 M1_31) T = true := ⟨[[2, 0, 0], [1, 3, 0], [1, 1,
  3]], by decide +kernel⟩

theorem deg1_31 : degLE 2 M1_31 = true := by decide +kernel

end AutoMath.RechtRe8.U
