module

public import AutoMath.RechtRe8.UM1S1111

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# Diagonal dominance for the shape `1111` with 1 marked letters
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core

theorem sdd1_1111_0 : ∃ T, checkSDD 1 (coefMat 0 M1_1111) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd1_1111_1 : ∃ T, checkSDD 1 (coefMat 1 M1_1111) T = true := ⟨[[1]], by decide +kernel⟩

theorem deg1_1111 : degLE 2 M1_1111 = true := by decide +kernel

end AutoMath.RechtRe8.U
