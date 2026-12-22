module

public import AutoMath.RechtRe7.LM1S0

/-!
# Diagonal dominance for the family `1_0`
-/

@[expose] public section

namespace AutoMath.RechtRe7.L

open AutoMath.RechtReL7Core

theorem deg1_0 : degLE 8 M1_0 = true := by decide +kernel

end AutoMath.RechtRe7.L
