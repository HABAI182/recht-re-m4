module

public import AutoMath.RechtReL7Core.Features
public import AutoMath.RechtRe7.UM0S0
public import AutoMath.RechtRe7.UM0S1
public import AutoMath.RechtRe7.UM0S2
public import AutoMath.RechtRe7.UM0S11
public import AutoMath.RechtRe7.UM0S3
public import AutoMath.RechtRe7.UM0S21
public import AutoMath.RechtRe7.UM0S111
public import AutoMath.RechtRe7.UM1S0
public import AutoMath.RechtRe7.UM1S1
public import AutoMath.RechtRe7.UM1S2
public import AutoMath.RechtRe7.UM1S11
public import AutoMath.RechtRe7.UM1S3
public import AutoMath.RechtRe7.UM1S21
public import AutoMath.RechtRe7.UM1S111

/-!
# The families, side U
-/

@[expose] public section

namespace AutoMath.RechtRe7.U

open AutoMath.RechtReL7Core

/-- The family `0_0`. -/
noncomputable def F0_0 : Fam := ⟨0, feats0_0, [7464960, 9268992, 4691520, 1240704, 181008, 13824,
  432], M0_0⟩

/-- The family `0_1`. -/
noncomputable def F0_1 : Fam := ⟨1, feats0_1, [1244160, 1337472, 559008, 113616, 11232, 432],
  M0_1⟩

/-- The family `0_2`. -/
noncomputable def F0_2 : Fam := ⟨2, feats0_2, [1377495072, 2027978856, 1292464512, 469203354,
  107180496, 16010298, 1566864, 97038, 3456, 54], M0_2⟩

/-- The family `0_11`. -/
noncomputable def F0_11 : Fam := ⟨2, feats0_11, [1058158080, 1597314816, 1045648440, 390438630,
  91826244, 14133258, 1426032, 91098, 3348, 54], M0_11⟩

/-- The family `0_3`. -/
noncomputable def F0_3 : Fam := ⟨3, feats0_3, [10077696, 13436928, 7599096, 2388906, 458109,
  55038, 4056, 168, 3], M0_3⟩

/-- The family `0_21`. -/
noncomputable def F0_21 : Fam := ⟨3, feats0_21, [595213920, 906756444, 608349042, 237484872,
  59887512, 10213488, 1194876, 94808, 4888, 148, 2], M0_21⟩

/-- The family `0_111`. -/
noncomputable def F0_111 : Fam := ⟨3, feats0_111, [952342272, 1432292544, 949586652, 366841548,
  91694187, 15526134, 1806345, 142752, 7341, 222, 3], M0_111⟩

/-- All families with 0 marked letters. -/
noncomputable def fams0 : List Fam := [F0_0, F0_1, F0_2, F0_11, F0_3, F0_21, F0_111]

/-- The family `1_0`. -/
noncomputable def F1_0 : Fam := ⟨0, feats1_0, [518400, 639360, 312336, 75600, 9072, 432], M1_0⟩

/-- The family `1_1`. -/
noncomputable def F1_1 : Fam := ⟨1, feats1_1, [72576, 70848, 25272, 3888, 216], M1_1⟩

/-- The family `1_2`. -/
noncomputable def F1_2 : Fam := ⟨2, feats1_2, [2361960, 2342277, 920727, 185490, 20358, 1161, 27],
  M1_2⟩

/-- The family `1_11`. -/
noncomputable def F1_11 : Fam := ⟨2, feats1_11, [14999390784, 28451225376, 24119626932,
  12073027320, 3967778601, 899696565, 143735877, 16190793, 1261035, 64719, 1971, 27], M1_11⟩

/-- The family `1_3`. -/
noncomputable def F1_3 : Fam := ⟨3, feats1_3, [1102248, 785133, 232551, 36666, 3246, 153, 3],
  M1_3⟩

/-- The family `1_21`. -/
noncomputable def F1_21 : Fam := ⟨3, feats1_21, [16930529280, 31670839296, 26899890048,
  13721441472, 4682981880, 1126893144, 196110526, 24876360, 2283438, 147960, 6426, 168, 2], M1_21⟩

/-- The family `1_111`. -/
noncomputable def F1_111 : Fam := ⟨3, feats1_111, [27776649600, 51067149840, 42722896284,
  21510564120, 7260708267, 1731208212, 299035788, 37709388, 3446010, 222588, 9648, 252, 3],
  M1_111⟩

/-- All families with 1 marked letters. -/
noncomputable def fams1 : List Fam := [F1_0, F1_1, F1_2, F1_11, F1_3, F1_21, F1_111]

end AutoMath.RechtRe7.U
