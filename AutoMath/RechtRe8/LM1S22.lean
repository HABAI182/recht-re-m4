module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the shape `22` with 1 marked letters, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M1_22_0 : List ZPoly := [[34503902, 6107122], [22227329, -3539681]]

/-- Row 1. -/
noncomputable def M1_22_1 : List ZPoly := [[22227329, -3539681], [32356706, 6576085]]

/-- The matrix of the shape `22`. -/
noncomputable def M1_22 : PMat := [M1_22_0, M1_22_1]

end AutoMath.RechtRe8.L
