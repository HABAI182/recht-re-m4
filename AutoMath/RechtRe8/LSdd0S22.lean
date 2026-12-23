module

public import AutoMath.RechtRe8.LM0S22

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# Diagonal dominance for the shape `22` with 0 marked letters
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core

theorem sdd0_22_0 : ∃ T, checkSDD 2 (coefMat 0 M0_22) T = true := ⟨[[4, 0], [-3, 3]], by
  decide +kernel⟩

theorem sdd0_22_1 : ∃ T, checkSDD 2 (coefMat 1 M0_22) T = true := ⟨[[2, 0], [1, 3]], by
  decide +kernel⟩

theorem deg0_22 : degLE 2 M0_22 = true := by decide +kernel

end AutoMath.RechtRe8.L
