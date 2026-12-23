module

public import AutoMath.RechtReL7Core.Defs

/-!
# The matrix of the shape `31` with 0 marked letters, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core

/-- Row 0. -/
noncomputable def M0_31_0 : List ZPoly := [[62811213, 7813781], [48083681, -3805043], [-44230703,
  -2562163]]

/-- Row 1. -/
noncomputable def M0_31_1 : List ZPoly := [[48083681, -3805043], [60201485, 8468161], [-41458607,
  -3097739]]

/-- Row 2. -/
noncomputable def M0_31_2 : List ZPoly := [[-44230703, -2562163], [-41458607, -3097739],
  [155193637, 7205401]]

/-- The matrix of the shape `31`. -/
noncomputable def M0_31 : PMat := [M0_31_0, M0_31_1, M0_31_2]

end AutoMath.RechtRe8.L
