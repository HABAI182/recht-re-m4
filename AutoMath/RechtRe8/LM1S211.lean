module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the shape `211` with 1 marked letters, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M1_211_0 : List ZPoly := [[6851182, 6019625], [-3319059, -3229512], [3709939,
  3121495]]

/-- Row 1. -/
noncomputable def M1_211_1 : List ZPoly := [[-3319059, -3229512], [27102660, 5860927], [16025899,
  -3243417]]

/-- Row 2. -/
noncomputable def M1_211_2 : List ZPoly := [[3709939, 3121495], [16025899, -3243417], [25627524,
  6113980]]

/-- The matrix of the shape `211`. -/
noncomputable def M1_211 : PMat := [M1_211_0, M1_211_1, M1_211_2]

end AutoMath.RechtRe8.L
