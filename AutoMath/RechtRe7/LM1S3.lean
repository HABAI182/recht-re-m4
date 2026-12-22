module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the family `1_3`, side L
-/

@[expose] public section

namespace AutoMath.RechtRe7.L

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M1_3_0 : List ZPoly := [[123189950976, 133548631392, 54405491268, 11257447820,
  1288818315, 80537231, 2418945, 22421]]

/-- The matrix of the family `1_3`. -/
noncomputable def M1_3 : PMat := [M1_3_0]

end AutoMath.RechtRe7.L
