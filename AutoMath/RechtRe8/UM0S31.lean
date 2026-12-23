module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the shape `31` with 0 marked letters, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M0_31_0 : List ZPoly := [[17390953, 7574848], [2611341, -2540316], [35301,
  -2619104]]

/-- Row 1. -/
noncomputable def M0_31_1 : List ZPoly := [[2611341, -2540316], [15040973, 8254756], [-411699,
  -2524872]]

/-- Row 2. -/
noncomputable def M0_31_2 : List ZPoly := [[35301, -2619104], [-411699, -2524872], [16430385,
  8195264]]

/-- The matrix of the shape `31`. -/
noncomputable def M0_31 : PMat := [M0_31_0, M0_31_1, M0_31_2]

end AutoMath.RechtRe8.U
