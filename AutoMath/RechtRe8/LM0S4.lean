module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the shape `4` with 0 marked letters, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M0_4_0 : List ZPoly := [[180182899, 2906855]]

/-- The matrix of the shape `4`. -/
noncomputable def M0_4 : PMat := [M0_4_0]

end AutoMath.RechtRe8.L
