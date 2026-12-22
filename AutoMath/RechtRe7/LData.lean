module

public import AutoMath.RechtReL7Core.Features
public import AutoMath.RechtRe7.LM0S0
public import AutoMath.RechtRe7.LM0S1
public import AutoMath.RechtRe7.LM0S2
public import AutoMath.RechtRe7.LM0S11
public import AutoMath.RechtRe7.LM0S3
public import AutoMath.RechtRe7.LM0S21
public import AutoMath.RechtRe7.LM0S111
public import AutoMath.RechtRe7.LM1S0
public import AutoMath.RechtRe7.LM1S1
public import AutoMath.RechtRe7.LM1S2
public import AutoMath.RechtRe7.LM1S11
public import AutoMath.RechtRe7.LM1S3
public import AutoMath.RechtRe7.LM1S21
public import AutoMath.RechtRe7.LM1S111

/-!
# The families, side L
-/

@[expose] public section

namespace AutoMath.RechtRe7.L

open AutoMath.RechtReL7Core

/-- The family `0_0`. -/
noncomputable def F0_0 : Fam := ⟨0, feats0_0, [1277337600, 1214023680, 488979072, 108217728,
  14215392, 1108512, 47520, 864], M0_0⟩

/-- The family `0_1`. -/
noncomputable def F0_1 : Fam := ⟨1, feats0_1, [72576000, 60566400, 20779200, 3752352, 376272,
  19872, 432], M0_1⟩

/-- The family `0_2`. -/
noncomputable def F0_2 : Fam := ⟨2, feats0_2, [12545280, 10017216, 3274452, 561114, 53190, 2646,
  54], M0_2⟩

/-- The family `0_11`. -/
noncomputable def F0_11 : Fam := ⟨2, feats0_11, [10206000, 8375400, 2821500, 499662, 49086, 2538,
  54], M0_11⟩

/-- The family `0_3`. -/
noncomputable def F0_3 : Fam := ⟨3, feats0_3, [8712000, 7609800, 2801100, 563874, 67125, 4731,
  183, 3], M0_3⟩

/-- The family `0_21`. -/
noncomputable def F0_21 : Fam := ⟨3, feats0_21, [6098400, 5249420, 1908938, 380698, 45020, 3160,
  122, 2], M0_21⟩

/-- The family `0_111`. -/
noncomputable def F0_111 : Fam := ⟨3, feats0_111, [9504000, 8097600, 2918100, 577608, 67917, 4749,
  183, 3], M0_111⟩

/-- All families with 0 marked letters. -/
noncomputable def fams0 : List Fam := [F0_0, F0_1, F0_2, F0_11, F0_3, F0_21, F0_111]

/-- The family `1_0`. -/
noncomputable def F1_0 : Fam := ⟨0, feats1_0, [3810240, 3120768, 1018224, 165456, 13392, 432],
  M1_0⟩

/-- The family `1_1`. -/
noncomputable def F1_1 : Fam := ⟨1, feats1_1, [349920, 225504, 53784, 5616, 216], M1_1⟩

/-- The family `1_2`. -/
noncomputable def F1_2 : Fam := ⟨2, feats1_2, [9450, 4185, 594, 27], M1_2⟩

/-- The family `1_11`. -/
noncomputable def F1_11 : Fam := ⟨2, feats1_11, [25194240, 25334208, 10829052, 2551176, 357831,
  29889, 1377, 27], M1_11⟩

/-- The family `1_3`. -/
noncomputable def F1_3 : Fam := ⟨3, feats1_3, [270, 57, 3], M1_3⟩

/-- The family `1_21`. -/
noncomputable def F1_21 : Fam := ⟨3, feats1_21, [29030400, 30113280, 13592544, 3487232, 556208,
  56480, 3566, 128, 2], M1_21⟩

/-- The family `1_111`. -/
noncomputable def F1_111 : Fam := ⟨3, feats1_111, [45722880, 46847808, 20924532, 5321568, 842907,
  85152, 5358, 192, 3], M1_111⟩

/-- All families with 1 marked letters. -/
noncomputable def fams1 : List Fam := [F1_0, F1_1, F1_2, F1_11, F1_3, F1_21, F1_111]

end AutoMath.RechtRe7.L
