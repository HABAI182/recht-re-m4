module

public import AutoMath.RechtReL7Core.Features
public import AutoMath.RechtRe6.LM0S0
public import AutoMath.RechtRe6.LM0S1
public import AutoMath.RechtRe6.LM0S2
public import AutoMath.RechtRe6.LM0S11
public import AutoMath.RechtRe6.LM0S3
public import AutoMath.RechtRe6.LM0S21
public import AutoMath.RechtRe6.LM0S111
public import AutoMath.RechtRe6.LM1S0
public import AutoMath.RechtRe6.LM1S1
public import AutoMath.RechtRe6.LM1S2
public import AutoMath.RechtRe6.LM1S11
public import AutoMath.RechtRe6.LM1S3
public import AutoMath.RechtRe6.LM1S21
public import AutoMath.RechtRe6.LM1S111

/-!
# The families, side L
-/

@[expose] public section

namespace AutoMath.RechtRe6.L

open AutoMath.RechtReL7Core

/-- The family `0_0`. -/
noncomputable def F0_0 : Fam := ⟨0, feats0_0, [14515200, 18161280, 9259488, 2464128, 361152,
  27648, 864], M0_0⟩

/-- The family `0_1`. -/
noncomputable def F0_1 : Fam := ⟨1, feats0_1, [1270080, 1357776, 564192, 114048, 11232, 432],
  M0_1⟩

/-- The family `0_2`. -/
noncomputable def F0_2 : Fam := ⟨2, feats0_2, [259200, 254880, 96498, 17658, 1566, 54], M0_2⟩

/-- The family `0_11`. -/
noncomputable def F0_11 : Fam := ⟨2, feats0_11, [190512, 197316, 79110, 15390, 1458, 54], M0_11⟩

/-- The family `0_3`. -/
noncomputable def F0_3 : Fam := ⟨3, feats0_3, [141120, 150864, 64893, 14478, 1776, 114, 3], M0_3⟩

/-- The family `0_21`. -/
noncomputable def F0_21 : Fam := ⟨3, feats0_21, [107520, 108544, 45008, 9820, 1190, 76, 2], M0_21⟩

/-- The family `0_111`. -/
noncomputable def F0_111 : Fam := ⟨3, feats0_111, [176400, 172410, 69771, 14964, 1794, 114, 3],
  M0_111⟩

/-- All families with 0 marked letters. -/
noncomputable def fams0 : List Fam := [F0_0, F0_1, F0_2, F0_11, F0_3, F0_21, F0_111]

/-- The family `1_0`. -/
noncomputable def F1_0 : Fam := ⟨0, feats1_0, [207360, 317952, 189216, 54864, 7776, 432], M1_0⟩

/-- The family `1_1`. -/
noncomputable def F1_1 : Fam := ⟨1, feats1_1, [31104, 38880, 17280, 3240, 216], M1_1⟩

/-- The family `1_2`. -/
noncomputable def F1_2 : Fam := ⟨2, feats1_2, [1512, 1350, 351, 27], M1_2⟩

/-- The family `1_11`. -/
noncomputable def F1_11 : Fam := ⟨2, feats1_11, [145800, 228420, 142722, 45819, 8019, 729, 27],
  M1_11⟩

/-- The family `1_3`. -/
noncomputable def F1_3 : Fam := ⟨3, feats1_3, [211680, 332136, 213060, 73290, 14709, 1731, 111,
  3], M1_3⟩

/-- The family `1_21`. -/
noncomputable def F1_21 : Fam := ⟨3, feats1_21, [176400, 253260, 153386, 50858, 9980, 1160, 74,
  2], M1_21⟩

/-- The family `1_111`. -/
noncomputable def F1_111 : Fam := ⟨3, feats1_111, [302400, 416160, 243876, 78888, 15213, 1749,
  111, 3], M1_111⟩

/-- All families with 1 marked letters. -/
noncomputable def fams1 : List Fam := [F1_0, F1_1, F1_2, F1_11, F1_3, F1_21, F1_111]

end AutoMath.RechtRe6.L
