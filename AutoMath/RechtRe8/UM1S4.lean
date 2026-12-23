module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the shape `4` with 1 marked letters, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M1_4_0 : List ZPoly := [[50528151, 361916]]

/-- The matrix of the shape `4`. -/
noncomputable def M1_4 : PMat := [M1_4_0]

end AutoMath.RechtRe8.U
