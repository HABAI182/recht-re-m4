module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the shape `1111` with 0 marked letters, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M0_1111_0 : List ZPoly := [[2345739, 2009552]]

/-- The matrix of the shape `1111`. -/
noncomputable def M0_1111 : PMat := [M0_1111_0]

end AutoMath.RechtRe8.U
