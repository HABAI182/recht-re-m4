module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the family `1_3`, side L
-/

@[expose] public section

namespace AutoMath.RechtRe6.L

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M1_3_0 : List ZPoly := [[1296489, 26248]]

/-- The matrix of the family `1_3`. -/
noncomputable def M1_3 : PMat := [M1_3_0]

end AutoMath.RechtRe6.L
