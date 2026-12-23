module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the shape `1111` with 1 marked letters, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M1_1111_0 : List ZPoly := [[2575799, 2238749]]

/-- The matrix of the shape `1111`. -/
noncomputable def M1_1111 : PMat := [M1_1111_0]

end AutoMath.RechtRe8.L
