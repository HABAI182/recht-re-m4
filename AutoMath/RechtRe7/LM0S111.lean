module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the family `0_111`, side L
-/

@[expose] public section

namespace AutoMath.RechtRe7.L

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M0_111_0 : List ZPoly := [[88192, 56153]]

/-- The matrix of the family `0_111`. -/
noncomputable def M0_111 : PMat := [M0_111_0]

end AutoMath.RechtRe7.L
