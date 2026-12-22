module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the family `0_3`, side U
-/

@[expose] public section

namespace AutoMath.RechtRe7.U

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M0_3_0 : List ZPoly := [[29053984689, 5264012826, 180290127, 4519332, 1068926]]

/-- The matrix of the family `0_3`. -/
noncomputable def M0_3 : PMat := [M0_3_0]

end AutoMath.RechtRe7.U
