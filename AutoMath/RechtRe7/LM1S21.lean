module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the family `1_21`, side L
-/

@[expose] public section

namespace AutoMath.RechtRe7.L

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M1_21_0 : List ZPoly := [[261825, 81718], [96504, -36059]]

/-- Row 1. -/
noncomputable def M1_21_1 : List ZPoly := [[96504, -36059], [298911, 72796]]

/-- The matrix of the family `1_21`. -/
noncomputable def M1_21 : PMat := [M1_21_0, M1_21_1]

end AutoMath.RechtRe7.L
