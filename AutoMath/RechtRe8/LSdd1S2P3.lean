module

public import AutoMath.RechtRe8.LM1S2

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# Diagonal dominance for the shape `2` with 1 marked letters
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core

theorem deg1_2 : degLE 9 M1_2 = true := by decide +kernel

end AutoMath.RechtRe8.L
