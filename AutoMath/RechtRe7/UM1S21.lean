module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the family `1_21`, side U
-/

@[expose] public section

namespace AutoMath.RechtRe7.U

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M1_21_0 : List ZPoly := [[27521103, 28143669, 868360], [-19908300, -13463151,
  -481667]]

/-- Row 1. -/
noncomputable def M1_21_1 : List ZPoly := [[-19908300, -13463151, -481667], [27813303, 27910446,
  865015]]

/-- The matrix of the family `1_21`. -/
noncomputable def M1_21 : PMat := [M1_21_0, M1_21_1]

end AutoMath.RechtRe7.U
