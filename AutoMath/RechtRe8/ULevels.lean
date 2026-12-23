module

public import AutoMath.RechtReP0Core.Weights
public import AutoMath.RechtRe8.UX0C0
public import AutoMath.RechtRe8.UX0C1
public import AutoMath.RechtRe8.UX0C2
public import AutoMath.RechtRe8.UX0C3
public import AutoMath.RechtRe8.UX0C4
public import AutoMath.RechtRe8.UX1C0
public import AutoMath.RechtRe8.UX1C1
public import AutoMath.RechtRe8.UX1C2
public import AutoMath.RechtRe8.UX1C3
public import AutoMath.RechtRe8.UX1C4

/-!
# The levels, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

/-- Polynomial `Q`. -/
noncomputable def Q : ZPoly := [386198438569574400, 668895138317598720, 531662231914283008,
  257229833173598208, 84690318524055552, 20084871919501312, 3540318237130752, 471438655488000,
  47681294893056, 3646651760640, 207686664192, 8544714752, 240156672, 4128768, 32768]

/-- Polynomial `R`. -/
noncomputable def R : ZPoly := [-12443642546855641088, -15837363241452634112,
  -9358441915403829248, -3403069787419574272, -850767446854893568, -154684990337253376,
  -21093407773261824, -2191522885533696, -174325684076544, -10565192974336, -480236044288,
  -15875571712, -360808448, -5046272, -32768]

/-- Polynomial `D0`. -/
noncomputable def D0 : ZPoly := [3065610240, 2257956864, 686813184, 110453760, 9907200, 470016,
  9216]

/-- Polynomial `D1`. -/
noncomputable def D1 : ZPoly := [4180377600, 4928532480, 2409357312, 636355584, 98426880, 8939520,
  442368, 9216]

/-- The level with 0 marked letters and 0 pairs. -/
noncomputable def lev0_0 : Lev := ⟨0, slots0_0, perms0, [234101145600, 328949268480, 203390410752,
  72654114816, 16528877568, 2484163584, 246693888, 15611904, 571392, 9216], X0_0⟩

/-- The level with 0 marked letters and 1 pairs. -/
noncomputable def lev0_1 : Lev := ⟨1, slots0_1, perms1, [33443020800, 42215178240, 23025033216,
  7089868800, 1348429824, 162247680, 12063744, 506880, 9216], X0_1⟩

/-- The level with 0 marked letters and 2 pairs. -/
noncomputable def lev0_2 : Lev := ⟨2, slots0_2, perms2, [155845831680, 189207634176, 99893743488,
  30130556544, 5728010112, 712563840, 58075776, 2994048, 88704, 1152], X0_2⟩

/-- The level with 0 marked letters and 3 pairs. -/
noncomputable def lev0_3 : Lev := ⟨3, slots0_3, perms3, [41229056, 29047744, 8092480, 1161600,
  91520, 3776, 64], X0_3⟩

/-- The level with 0 marked letters and 4 pairs. -/
noncomputable def lev0_4 : Lev := ⟨4, slots0_4, perms4, [53572004640, 63809050404, 34365120944,
  11049223295, 2357156230, 350411226, 37048430, 2786464, 146130, 5090, 106, 1], X0_4⟩

/-- All levels with 0 marked letters. -/
noncomputable def levs0 : List Lev := [lev0_0, lev0_1, lev0_2, lev0_3, lev0_4]

/-- The level with 1 marked letters and 0 pairs. -/
noncomputable def lev1_0 : Lev := ⟨0, slots1_0, perms0, [696729600, 1016893440, 627277824,
  212235264, 42577920, 5068800, 331776, 9216], X1_0⟩

/-- The level with 1 marked letters and 1 pairs. -/
noncomputable def lev1_1 : Lev := ⟨1, slots1_1, perms1, [74649600, 94141440, 48397824, 12985344,
  1916928, 147456, 4608], X1_1⟩

/-- The level with 1 marked letters and 2 pairs. -/
noncomputable def lev1_2 : Lev := ⟨2, slots1_2, perms2, [380160, 332352, 103104, 13248, 576],
  X1_2⟩

/-- The level with 1 marked letters and 3 pairs. -/
noncomputable def lev1_3 : Lev := ⟨3, slots1_3, perms3, [170069856, 149455328, 52004832, 9583200,
  1026080, 64416, 2208, 32], X1_3⟩

/-- The level with 1 marked letters and 4 pairs. -/
noncomputable def lev1_4 : Lev := ⟨4, slots1_4, perms4, [267860023200, 372617256660, 235634655124,
  89611237419, 22835004445, 4109212360, 535653376, 50980750, 3517114, 171580, 5620, 111, 1], X1_4⟩

/-- All levels with 1 marked letters. -/
noncomputable def levs1 : List Lev := [lev1_0, lev1_1, lev1_2, lev1_3, lev1_4]

end AutoMath.RechtRe8.U
