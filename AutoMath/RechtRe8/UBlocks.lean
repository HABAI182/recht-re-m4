module

public import AutoMath.RechtReP0Core.Weights
public import AutoMath.RechtRe8.UM0S0
public import AutoMath.RechtRe8.UM0S1
public import AutoMath.RechtRe8.UM0S2
public import AutoMath.RechtRe8.UM0S11
public import AutoMath.RechtRe8.UM0S3
public import AutoMath.RechtRe8.UM0S21
public import AutoMath.RechtRe8.UM0S111
public import AutoMath.RechtRe8.UM0S4
public import AutoMath.RechtRe8.UM0S31
public import AutoMath.RechtRe8.UM0S22
public import AutoMath.RechtRe8.UM0S211
public import AutoMath.RechtRe8.UM0S1111
public import AutoMath.RechtRe8.UM1S0
public import AutoMath.RechtRe8.UM1S1
public import AutoMath.RechtRe8.UM1S2
public import AutoMath.RechtRe8.UM1S11
public import AutoMath.RechtRe8.UM1S3
public import AutoMath.RechtRe8.UM1S21
public import AutoMath.RechtRe8.UM1S111
public import AutoMath.RechtRe8.UM1S4
public import AutoMath.RechtRe8.UM1S31
public import AutoMath.RechtRe8.UM1S22
public import AutoMath.RechtRe8.UM1S211
public import AutoMath.RechtRe8.UM1S1111

/-!
# The shapes with their matrices, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

/-- The shape `0` with 0 marked letters. -/
noncomputable def blk0_0 : Blk := ⟨shape0, [1], M0_0⟩

/-- The shapes with 0 marked letters and 0 pairs. -/
noncomputable def blks0_0 : List Blk := [blk0_0]

/-- The shape `1` with 0 marked letters. -/
noncomputable def blk0_1 : Blk := ⟨shape1, [1], M0_1⟩

/-- The shapes with 0 marked letters and 1 pairs. -/
noncomputable def blks0_1 : List Blk := [blk0_1]

/-- The shape `2` with 0 marked letters. -/
noncomputable def blk0_2 : Blk := ⟨shape2, [7744, 3344, 537, 38, 1], M0_2⟩

/-- The shape `11` with 0 marked letters. -/
noncomputable def blk0_11 : Blk := ⟨shape11, [48600, 28620, 6666, 769, 44, 1], M0_11⟩

/-- The shapes with 0 marked letters and 2 pairs. -/
noncomputable def blks0_2 : List Blk := [blk0_2, blk0_11]

/-- The shape `3` with 0 marked letters. -/
noncomputable def blk0_3 : Blk := ⟨shape3, [24393600, 23979120, 10223216, 2469144, 369552, 35103,
  2067, 69, 1], M0_3⟩

/-- The shape `21` with 0 marked letters. -/
noncomputable def blk0_21 : Blk := ⟨shape21, [4802490, 4273038, 1607938, 332006, 40654, 2954, 118,
  2], M0_21⟩

/-- The shape `111` with 0 marked letters. -/
noncomputable def blk0_111 : Blk := ⟨shape111, [15552000, 16156800, 7275000, 1855604, 293422,
  29471, 1837, 65, 1], M0_111⟩

/-- The shapes with 0 marked letters and 3 pairs. -/
noncomputable def blks0_3 : List Blk := [blk0_3, blk0_21, blk0_111]

/-- The shape `4` with 0 marked letters. -/
noncomputable def blk0_4 : Blk := ⟨shape4, [39600, 21860, 4190, 340, 10], M0_4⟩

/-- The shape `31` with 0 marked letters. -/
noncomputable def blk0_31 : Blk := ⟨shape31, [26400, 13620, 2538, 204, 6], M0_31⟩

/-- The shape `22` with 0 marked letters. -/
noncomputable def blk0_22 : Blk := ⟨shape22, [18480, 9248, 1700, 136, 4], M0_22⟩

/-- The shape `211` with 0 marked letters. -/
noncomputable def blk0_211 : Blk := ⟨shape211, [42768, 21114, 3843, 306, 9], M0_211⟩

/-- The shape `1111` with 0 marked letters. -/
noncomputable def blk0_1111 : Blk := ⟨shape1111, [30240, 14484, 2586, 204, 6], M0_1111⟩

/-- The shapes with 0 marked letters and 4 pairs. -/
noncomputable def blks0_4 : List Blk := [blk0_4, blk0_31, blk0_22, blk0_211, blk0_1111]

/-- The shape `0` with 1 marked letters. -/
noncomputable def blk1_0 : Blk := ⟨shape0, [1], M1_0⟩

/-- The shapes with 1 marked letters and 0 pairs. -/
noncomputable def blks1_0 : List Blk := [blk1_0]

/-- The shape `1` with 1 marked letters. -/
noncomputable def blk1_1 : Blk := ⟨shape1, [1], M1_1⟩

/-- The shapes with 1 marked letters and 1 pairs. -/
noncomputable def blks1_1 : List Blk := [blk1_1]

/-- The shape `2` with 1 marked letters. -/
noncomputable def blk1_2 : Blk := ⟨shape2, [70, 17, 1], M1_2⟩

/-- The shape `11` with 1 marked letters. -/
noncomputable def blk1_11 : Blk := ⟨shape11, [18817920, 19207584, 8483070, 2118659, 327461, 32090,
  1948, 67, 1], M1_11⟩

/-- The shapes with 1 marked letters and 2 pairs. -/
noncomputable def blks1_2 : List Blk := [blk1_2, blk1_11]

/-- The shape `3` with 1 marked letters. -/
noncomputable def blk1_3 : Blk := ⟨shape3, [450, 185, 24, 1], M1_3⟩

/-- The shape `21` with 1 marked letters. -/
noncomputable def blk1_21 : Blk := ⟨shape21, [1843200, 1904640, 828032, 196640, 27584, 2288, 104,
  2], M1_21⟩

/-- The shape `111` with 1 marked letters. -/
noncomputable def blk1_111 : Blk := ⟨shape111, [5080320, 6136704, 3200228, 942105, 171417, 19758,
  1410, 57, 1], M1_111⟩

/-- The shapes with 1 marked letters and 3 pairs. -/
noncomputable def blks1_3 : List Blk := [blk1_3, blk1_21, blk1_111]

/-- The shape `4` with 1 marked letters. -/
noncomputable def blk1_4 : Blk := ⟨shape4, [21600, 14460, 3230, 300, 10], M1_4⟩

/-- The shape `31` with 1 marked letters. -/
noncomputable def blk1_31 : Blk := ⟨shape31, [15120, 9132, 1962, 180, 6], M1_31⟩

/-- The shape `22` with 1 marked letters. -/
noncomputable def blk1_22 : Blk := ⟨shape22, [10800, 6240, 1316, 120, 4], M1_22⟩

/-- The shape `211` with 1 marked letters. -/
noncomputable def blk1_211 : Blk := ⟨shape211, [25200, 14310, 2979, 270, 9], M1_211⟩

/-- The shape `1111` with 1 marked letters. -/
noncomputable def blk1_1111 : Blk := ⟨shape1111, [18144, 9900, 2010, 180, 6], M1_1111⟩

/-- The shapes with 1 marked letters and 4 pairs. -/
noncomputable def blks1_4 : List Blk := [blk1_4, blk1_31, blk1_22, blk1_211, blk1_1111]

end AutoMath.RechtRe8.U
