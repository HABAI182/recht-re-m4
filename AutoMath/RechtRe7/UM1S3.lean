module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the family `1_3`, side U
-/

@[expose] public section

namespace AutoMath.RechtRe7.U

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M1_3_0 : List ZPoly := [[11462878828224, 12271283324136, 5482441504506,
  1296884130399, 171605986529, 12650059563, 571512623, 27631110, 1167230]]

/-- The matrix of the family `1_3`. -/
noncomputable def M1_3 : PMat := [M1_3_0]

end AutoMath.RechtRe7.U
