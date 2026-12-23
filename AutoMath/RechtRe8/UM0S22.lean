module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the shape `22` with 0 marked letters, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M0_22_0 : List ZPoly := [[7805481, 6001967], [-2997201, -2990071]]

/-- Row 1. -/
noncomputable def M0_22_1 : List ZPoly := [[-2997201, -2990071], [7697832, 5882540]]

/-- The matrix of the shape `22`. -/
noncomputable def M0_22 : PMat := [M0_22_0, M0_22_1]

end AutoMath.RechtRe8.U
