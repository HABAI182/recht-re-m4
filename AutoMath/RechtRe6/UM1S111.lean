module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the family `1_111`, side U
-/

@[expose] public section

namespace AutoMath.RechtRe6.U

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M1_111_0 : List ZPoly := [[671509, 202870]]

/-- The matrix of the family `1_111`. -/
noncomputable def M1_111 : PMat := [M1_111_0]

end AutoMath.RechtRe6.U
