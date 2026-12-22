module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the family `1_21`, side L
-/

@[expose] public section

namespace AutoMath.RechtRe6.L

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M1_21_0 : List ZPoly := [[114708, 94301], [90213, -39166]]

/-- Row 1. -/
noncomputable def M1_21_1 : List ZPoly := [[90213, -39166], [133326, 78329]]

/-- The matrix of the family `1_21`. -/
noncomputable def M1_21 : PMat := [M1_21_0, M1_21_1]

end AutoMath.RechtRe6.L
