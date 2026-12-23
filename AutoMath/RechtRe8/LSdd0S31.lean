module

public import AutoMath.RechtRe8.LM0S31

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# Diagonal dominance for the shape `31` with 0 marked letters
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core

theorem sdd0_31_0 : ∃ T, checkSDD 3 (coefMat 0 M0_31) T = true := ⟨[[6, 0, 0], [-4, 4, 0], [1, 1,
  3]], by decide +kernel⟩

theorem sdd0_31_1 : ∃ T, checkSDD 3 (coefMat 1 M0_31) T = true := ⟨[[4, 0, 0], [3, 3, 0], [3, 1,
  3]], by decide +kernel⟩

theorem deg0_31 : degLE 2 M0_31 = true := by decide +kernel

end AutoMath.RechtRe8.L
