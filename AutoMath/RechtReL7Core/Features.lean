module

public import AutoMath.RechtReL7Core.Defs

/-!
# The fourteen families of features

`featsH_mu` lists the features for the shape `(n - |mu|, mu)`, for words without marked letter
(`H = 0`) and with one marked letter (`H = 1`). The label strings have length at most three.
-/

@[expose] public section

namespace AutoMath.RechtReL7Core

/-- The 9 features of the shape with second part `0`, no marked letter. -/
def feats0_0 : List Feat := [⟨[], [(1, [])]⟩, ⟨[0], [(1, [])]⟩, ⟨[0, 0], [(1, [])]⟩, ⟨[0, 1], [(1,
  [])]⟩, ⟨[0, 0, 0], [(1, [])]⟩, ⟨[0, 0, 1], [(1, [])]⟩, ⟨[0, 1, 0], [(1, [])]⟩, ⟨[0, 1, 1], [(1,
  [])]⟩, ⟨[0, 1, 2], [(1, [])]⟩]

/-- The 14 features of the shape with second part `1`, no marked letter. -/
def feats0_1 : List Feat := [⟨[0], [(1, [0])]⟩, ⟨[0, 0], [(1, [0])]⟩, ⟨[0, 1], [(1, [0])]⟩, ⟨[0,
  1], [(1, [1])]⟩, ⟨[0, 0, 0], [(1, [0])]⟩, ⟨[0, 0, 1], [(1, [0])]⟩, ⟨[0, 0, 1], [(1, [2])]⟩, ⟨[0,
  1, 0], [(1, [0])]⟩, ⟨[0, 1, 0], [(1, [1])]⟩, ⟨[0, 1, 1], [(1, [0])]⟩, ⟨[0, 1, 1], [(1, [1])]⟩,
  ⟨[0, 1, 2], [(1, [0])]⟩, ⟨[0, 1, 2], [(1, [1])]⟩, ⟨[0, 1, 2], [(1, [2])]⟩]

/-- The 7 features of the shape with second part `2`, no marked letter. -/
def feats0_2 : List Feat := [⟨[0, 1], [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[0, 0, 1], [(1, [0, 2]), (1,
  [2, 0])]⟩, ⟨[0, 1, 0], [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[0, 1, 1], [(1, [0, 1]), (1, [1, 0])]⟩,
  ⟨[0, 1, 2], [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[0, 1, 2], [(1, [0, 2]), (1, [2, 0])]⟩, ⟨[0, 1, 2],
  [(1, [1, 2]), (1, [2, 1])]⟩]

/-- The 7 features of the shape with second part `11`, no marked letter. -/
def feats0_11 : List Feat := [⟨[0, 1], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[0, 0, 1], [(1, [0, 2]),
  (-1, [2, 0])]⟩, ⟨[0, 1, 0], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[0, 1, 1], [(1, [0, 1]), (-1, [1,
  0])]⟩, ⟨[0, 1, 2], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[0, 1, 2], [(1, [0, 2]), (-1, [2, 0])]⟩, ⟨[0,
  1, 2], [(1, [1, 2]), (-1, [2, 1])]⟩]

/-- The 1 features of the shape with second part `3`, no marked letter. -/
def feats0_3 : List Feat := [⟨[0, 1, 2], [(1, [0, 1, 2]), (1, [0, 2, 1]), (1, [1, 0, 2]), (1, [2,
  0, 1]), (1, [1, 2, 0]), (1, [2, 1, 0])]⟩]

/-- The 2 features of the shape with second part `21`, no marked letter. -/
def feats0_21 : List Feat := [⟨[0, 1, 2], [(2, [0, 1, 2]), (1, [0, 2, 1]), (-2, [1, 0, 2]), (-1,
  [2, 0, 1]), (-1, [1, 2, 0]), (1, [2, 1, 0])]⟩, ⟨[0, 1, 2], [(1, [0, 1, 2]), (2, [0, 2, 1]), (-1,
  [1, 0, 2]), (-2, [2, 0, 1]), (1, [1, 2, 0]), (-1, [2, 1, 0])]⟩]

/-- The 1 features of the shape with second part `111`, no marked letter. -/
def feats0_111 : List Feat := [⟨[0, 1, 2], [(1, [0, 1, 2]), (-1, [0, 2, 1]), (-1, [1, 0, 2]), (1,
  [2, 0, 1]), (1, [1, 2, 0]), (-1, [2, 1, 0])]⟩]

/-- The 23 features of the shape with second part `0`, one marked letter. -/
def feats1_0 : List Feat := [⟨[], [(1, [])]⟩, ⟨[0], [(1, [])]⟩, ⟨[1], [(1, [])]⟩, ⟨[0, 0], [(1,
  [])]⟩, ⟨[0, 1], [(1, [])]⟩, ⟨[1, 0], [(1, [])]⟩, ⟨[1, 1], [(1, [])]⟩, ⟨[1, 2], [(1, [])]⟩, ⟨[0,
  0, 0], [(1, [])]⟩, ⟨[0, 0, 1], [(1, [])]⟩, ⟨[0, 1, 0], [(1, [])]⟩, ⟨[0, 1, 1], [(1, [])]⟩, ⟨[0,
  1, 2], [(1, [])]⟩, ⟨[1, 0, 0], [(1, [])]⟩, ⟨[1, 0, 1], [(1, [])]⟩, ⟨[1, 0, 2], [(1, [])]⟩, ⟨[1,
  1, 0], [(1, [])]⟩, ⟨[1, 1, 1], [(1, [])]⟩, ⟨[1, 1, 2], [(1, [])]⟩, ⟨[1, 2, 0], [(1, [])]⟩, ⟨[1,
  2, 1], [(1, [])]⟩, ⟨[1, 2, 2], [(1, [])]⟩, ⟨[1, 2, 3], [(1, [])]⟩]

/-- The 28 features of the shape with second part `1`, one marked letter. -/
def feats1_1 : List Feat := [⟨[1], [(1, [0])]⟩, ⟨[0, 1], [(1, [1])]⟩, ⟨[1, 0], [(1, [0])]⟩, ⟨[1,
  1], [(1, [0])]⟩, ⟨[1, 2], [(1, [0])]⟩, ⟨[1, 2], [(1, [1])]⟩, ⟨[0, 0, 1], [(1, [2])]⟩, ⟨[0, 1,
  0], [(1, [1])]⟩, ⟨[0, 1, 1], [(1, [1])]⟩, ⟨[0, 1, 2], [(1, [1])]⟩, ⟨[0, 1, 2], [(1, [2])]⟩, ⟨[1,
  0, 0], [(1, [0])]⟩, ⟨[1, 0, 1], [(1, [0])]⟩, ⟨[1, 0, 2], [(1, [0])]⟩, ⟨[1, 0, 2], [(1, [2])]⟩,
  ⟨[1, 1, 0], [(1, [0])]⟩, ⟨[1, 1, 1], [(1, [0])]⟩, ⟨[1, 1, 2], [(1, [0])]⟩, ⟨[1, 1, 2], [(1,
  [2])]⟩, ⟨[1, 2, 0], [(1, [0])]⟩, ⟨[1, 2, 0], [(1, [1])]⟩, ⟨[1, 2, 1], [(1, [0])]⟩, ⟨[1, 2, 1],
  [(1, [1])]⟩, ⟨[1, 2, 2], [(1, [0])]⟩, ⟨[1, 2, 2], [(1, [1])]⟩, ⟨[1, 2, 3], [(1, [0])]⟩, ⟨[1, 2,
  3], [(1, [1])]⟩, ⟨[1, 2, 3], [(1, [2])]⟩]

/-- The 10 features of the shape with second part `2`, one marked letter. -/
def feats1_2 : List Feat := [⟨[1, 2], [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[0, 1, 2], [(1, [1, 2]), (1,
  [2, 1])]⟩, ⟨[1, 0, 2], [(1, [0, 2]), (1, [2, 0])]⟩, ⟨[1, 1, 2], [(1, [0, 2]), (1, [2, 0])]⟩,
  ⟨[1, 2, 0], [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[1, 2, 1], [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[1, 2, 2],
  [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[1, 2, 3], [(1, [0, 1]), (1, [1, 0])]⟩, ⟨[1, 2, 3], [(1, [0, 2]),
  (1, [2, 0])]⟩, ⟨[1, 2, 3], [(1, [1, 2]), (1, [2, 1])]⟩]

/-- The 10 features of the shape with second part `11`, one marked letter. -/
def feats1_11 : List Feat := [⟨[1, 2], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[0, 1, 2], [(1, [1, 2]),
  (-1, [2, 1])]⟩, ⟨[1, 0, 2], [(1, [0, 2]), (-1, [2, 0])]⟩, ⟨[1, 1, 2], [(1, [0, 2]), (-1, [2,
  0])]⟩, ⟨[1, 2, 0], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[1, 2, 1], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[1,
  2, 2], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[1, 2, 3], [(1, [0, 1]), (-1, [1, 0])]⟩, ⟨[1, 2, 3], [(1,
  [0, 2]), (-1, [2, 0])]⟩, ⟨[1, 2, 3], [(1, [1, 2]), (-1, [2, 1])]⟩]

/-- The 1 features of the shape with second part `3`, one marked letter. -/
def feats1_3 : List Feat := [⟨[1, 2, 3], [(1, [0, 1, 2]), (1, [0, 2, 1]), (1, [1, 0, 2]), (1, [2,
  0, 1]), (1, [1, 2, 0]), (1, [2, 1, 0])]⟩]

/-- The 2 features of the shape with second part `21`, one marked letter. -/
def feats1_21 : List Feat := [⟨[1, 2, 3], [(2, [0, 1, 2]), (1, [0, 2, 1]), (-2, [1, 0, 2]), (-1,
  [2, 0, 1]), (-1, [1, 2, 0]), (1, [2, 1, 0])]⟩, ⟨[1, 2, 3], [(1, [0, 1, 2]), (2, [0, 2, 1]), (-1,
  [1, 0, 2]), (-2, [2, 0, 1]), (1, [1, 2, 0]), (-1, [2, 1, 0])]⟩]

/-- The 1 features of the shape with second part `111`, one marked letter. -/
def feats1_111 : List Feat := [⟨[1, 2, 3], [(1, [0, 1, 2]), (-1, [0, 2, 1]), (-1, [1, 0, 2]), (1,
  [2, 0, 1]), (1, [1, 2, 0]), (-1, [2, 1, 0])]⟩]

/-- All features with no marked letter are well formed. -/
theorem feats0_wf :
    feats0_0.all (Feat.wf 0 0) = true ∧
    feats0_1.all (Feat.wf 0 1) = true ∧
    feats0_2.all (Feat.wf 0 2) = true ∧
    feats0_11.all (Feat.wf 0 2) = true ∧
    feats0_3.all (Feat.wf 0 3) = true ∧
    feats0_21.all (Feat.wf 0 3) = true ∧
    feats0_111.all (Feat.wf 0 3) = true := by
  decide +kernel

/-- All features with one marked letter are well formed. -/
theorem feats1_wf :
    feats1_0.all (Feat.wf 1 0) = true ∧
    feats1_1.all (Feat.wf 1 1) = true ∧
    feats1_2.all (Feat.wf 1 2) = true ∧
    feats1_11.all (Feat.wf 1 2) = true ∧
    feats1_3.all (Feat.wf 1 3) = true ∧
    feats1_21.all (Feat.wf 1 3) = true ∧
    feats1_111.all (Feat.wf 1 3) = true := by
  decide +kernel

end AutoMath.RechtReL7Core
