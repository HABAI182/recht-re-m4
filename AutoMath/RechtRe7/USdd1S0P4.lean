module

public import AutoMath.RechtRe7.UM1S0

/-!
# Diagonal dominance for the family `1_0`
-/

@[expose] public section

namespace AutoMath.RechtRe7.U

open AutoMath.RechtReL7Core

/-- A vector in the kernel of the matrix. -/
noncomputable def y1_0 : List ZPoly := [[729, 243, 27, 1], [81, 18, 1], [648, 225, 26, 1], [9, 1],
  [72, 17, 1], [72, 17, 1], [72, 17, 1], [504, 191, 24, 1], [1], [8, 1], [8, 1], [8, 1], [56, 15,
  1], [8, 1], [8, 1], [56, 15, 1], [8, 1], [8, 1], [56, 15, 1], [56, 15, 1], [56, 15, 1], [56, 15,
  1], [336, 146, 21, 1]]

theorem ker1_0 : kerCheck 23 M1_0 y1_0 = true := by decide +kernel

end AutoMath.RechtRe7.U
