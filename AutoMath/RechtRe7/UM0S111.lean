module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the family `0_111`, side U
-/

@[expose] public section

namespace AutoMath.RechtRe7.U

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M0_111_0 : List ZPoly := [[22257645, 20258546, 681224]]

/-- The matrix of the family `0_111`. -/
noncomputable def M0_111 : PMat := [M0_111_0]

end AutoMath.RechtRe7.U
