module

public import AutoMath.RechtRe8.UM1S1

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# Diagonal dominance for the shape `1` with 1 marked letters
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core

theorem deg1_1 : degLE 15 M1_1 = true := by decide +kernel

end AutoMath.RechtRe8.U
