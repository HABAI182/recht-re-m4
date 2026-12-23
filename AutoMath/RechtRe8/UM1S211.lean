module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the shape `211` with 1 marked letters, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M1_211_0 : List ZPoly := [[6491341, 5376205], [-3322741, -2789453], [3344966,
  2827122]]

/-- Row 1. -/
noncomputable def M1_211_1 : List ZPoly := [[-3322741, -2789453], [6978784, 5410656], [-2865399,
  -2793775]]

/-- Row 2. -/
noncomputable def M1_211_2 : List ZPoly := [[3344966, 2827122], [-2865399, -2793775], [6845035,
  5452151]]

/-- The matrix of the shape `211`. -/
noncomputable def M1_211 : PMat := [M1_211_0, M1_211_1, M1_211_2]

end AutoMath.RechtRe8.U
