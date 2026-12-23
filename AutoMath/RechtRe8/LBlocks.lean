module

public import AutoMath.RechtReP0Core.Weights
public import AutoMath.RechtRe8.LM0S0
public import AutoMath.RechtRe8.LM0S1
public import AutoMath.RechtRe8.LM0S2
public import AutoMath.RechtRe8.LM0S11
public import AutoMath.RechtRe8.LM0S3
public import AutoMath.RechtRe8.LM0S21
public import AutoMath.RechtRe8.LM0S111
public import AutoMath.RechtRe8.LM0S4
public import AutoMath.RechtRe8.LM0S31
public import AutoMath.RechtRe8.LM0S22
public import AutoMath.RechtRe8.LM0S211
public import AutoMath.RechtRe8.LM0S1111
public import AutoMath.RechtRe8.LM1S0
public import AutoMath.RechtRe8.LM1S1
public import AutoMath.RechtRe8.LM1S2
public import AutoMath.RechtRe8.LM1S11
public import AutoMath.RechtRe8.LM1S3
public import AutoMath.RechtRe8.LM1S21
public import AutoMath.RechtRe8.LM1S111
public import AutoMath.RechtRe8.LM1S4
public import AutoMath.RechtRe8.LM1S31
public import AutoMath.RechtRe8.LM1S22
public import AutoMath.RechtRe8.LM1S211
public import AutoMath.RechtRe8.LM1S1111

/-!
# The shapes with their matrices, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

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
noncomputable def blk0_2 : Blk := ⟨shape2, [23716, 7700, 933, 50, 1], M0_2⟩

/-- The shape `11` with 0 marked letters. -/
noncomputable def blk0_11 : Blk := ⟨shape11, [219024, 94536, 16233, 1387, 59, 1], M0_11⟩

/-- The shapes with 0 marked letters and 2 pairs. -/
noncomputable def blks0_2 : List Blk := [blk0_2, blk0_11]

/-- The shape `3` with 0 marked letters. -/
noncomputable def blk0_3 : Blk := ⟨shape3, [295134840, 209496924, 64763054, 11388441, 1246017,
  86862, 3768, 93, 1], M0_3⟩

/-- The shape `21` with 0 marked letters. -/
noncomputable def blk0_21 : Blk := ⟨shape21, [45158400, 28654080, 7742464, 1155104, 102784, 5456,
  160, 2], M0_21⟩

/-- The shape `111` with 0 marked letters. -/
noncomputable def blk0_111 : Blk := ⟨shape111, [212015232, 156560976, 50361456, 9218921, 1050577,
  76334, 3454, 89, 1], M0_111⟩

/-- The shapes with 0 marked letters and 3 pairs. -/
noncomputable def blks0_3 : List Blk := [blk0_3, blk0_21, blk0_111]

/-- The shape `4` with 0 marked letters. -/
noncomputable def blk0_4 : Blk := ⟨shape4, [30576, 11452, 1558, 92, 2], M0_4⟩

/-- The shape `31` with 0 marked letters. -/
noncomputable def blk0_31 : Blk := ⟨shape31, [96096, 35004, 4698, 276, 6], M0_31⟩

/-- The shape `22` with 0 marked letters. -/
noncomputable def blk0_22 : Blk := ⟨shape22, [65520, 23552, 3140, 184, 4], M0_22⟩

/-- The shape `211` with 0 marked letters. -/
noncomputable def blk0_211 : Blk := ⟨shape211, [149688, 53406, 7083, 414, 9], M0_211⟩

/-- The shape `1111` with 0 marked letters. -/
noncomputable def blk0_1111 : Blk := ⟨shape1111, [102960, 36156, 4746, 276, 6], M0_1111⟩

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
noncomputable def blk1_2 : Blk := ⟨shape2, [130, 23, 1], M1_2⟩

/-- The shape `11` with 1 marked letters. -/
noncomputable def blk1_11 : Blk := ⟨shape11, [1254528, 733392, 177744, 22865, 1647, 63, 1], M1_11⟩

/-- The shapes with 1 marked letters and 2 pairs. -/
noncomputable def blks1_2 : List Blk := [blk1_2, blk1_11]

/-- The shape `3` with 1 marked letters. -/
noncomputable def blk1_3 : Blk := ⟨shape3, [1248, 356, 33, 1], M1_3⟩

/-- The shape `21` with 1 marked letters. -/
noncomputable def blk1_21 : Blk := ⟨shape21, [23189166, 16249662, 4841654, 795398, 77834, 4538,
  146, 2], M1_21⟩

/-- The shape `111` with 1 marked letters. -/
noncomputable def blk1_111 : Blk := ⟨shape111, [97574400, 79654080, 28294784, 5713932, 717672,
  57423, 2859, 81, 1], M1_111⟩

/-- The shapes with 1 marked letters and 3 pairs. -/
noncomputable def blks1_3 : List Blk := [blk1_3, blk1_21, blk1_111]

/-- The shape `4` with 1 marked letters. -/
noncomputable def blk1_4 : Blk := ⟨shape4, [20592, 8604, 1294, 84, 2], M1_4⟩

/-- The shape `31` with 1 marked letters. -/
noncomputable def blk1_31 : Blk := ⟨shape31, [65520, 26412, 3906, 252, 6], M1_31⟩

/-- The shape `22` with 1 marked letters. -/
noncomputable def blk1_22 : Blk := ⟨shape22, [44928, 17808, 2612, 168, 4], M1_22⟩

/-- The shape `211` with 1 marked letters. -/
noncomputable def blk1_211 : Blk := ⟨shape211, [102960, 40446, 5895, 378, 9], M1_211⟩

/-- The shape `1111` with 1 marked letters. -/
noncomputable def blk1_1111 : Blk := ⟨shape1111, [71280, 27468, 3954, 252, 6], M1_1111⟩

/-- The shapes with 1 marked letters and 4 pairs. -/
noncomputable def blks1_4 : List Blk := [blk1_4, blk1_31, blk1_22, blk1_211, blk1_1111]

end AutoMath.RechtRe8.L
