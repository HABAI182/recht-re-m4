module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the family `0_21`, side U
-/

@[expose] public section

namespace AutoMath.RechtRe6.U

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M0_21_0 : List ZPoly := [[857867, 268968], [-685285, -127422]]

/-- Row 1. -/
noncomputable def M0_21_1 : List ZPoly := [[-685285, -127422], [902129, 260202]]

/-- The matrix of the family `0_21`. -/
noncomputable def M0_21 : PMat := [M0_21_0, M0_21_1]

end AutoMath.RechtRe6.U
