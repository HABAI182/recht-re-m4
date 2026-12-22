module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the family `1_3`, side U
-/

@[expose] public section

namespace AutoMath.RechtRe6.U

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M1_3_0 : List ZPoly := [[4677043, 91278]]

/-- The matrix of the family `1_3`. -/
noncomputable def M1_3 : PMat := [M1_3_0]

end AutoMath.RechtRe6.U
