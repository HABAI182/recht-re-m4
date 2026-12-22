module

public import AutoMath.RechtRe7.LM1S1

/-!
# Diagonal dominance for the family `1_1`
-/

@[expose] public section

namespace AutoMath.RechtRe7.L

open AutoMath.RechtReL7Core

theorem deg1_1 : degLE 8 M1_1 = true := by decide +kernel

end AutoMath.RechtRe7.L
