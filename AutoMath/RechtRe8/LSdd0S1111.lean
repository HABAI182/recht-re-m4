module

public import AutoMath.RechtRe8.LM0S1111

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# Diagonal dominance for the shape `1111` with 0 marked letters
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core

theorem sdd0_1111_0 : ∃ T, checkSDD 1 (coefMat 0 M0_1111) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd0_1111_1 : ∃ T, checkSDD 1 (coefMat 1 M0_1111) T = true := ⟨[[1]], by decide +kernel⟩

theorem deg0_1111 : degLE 2 M0_1111 = true := by decide +kernel

end AutoMath.RechtRe8.L
