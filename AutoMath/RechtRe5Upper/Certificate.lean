module

public import AutoMath.RechtReL7Core.Defs

/-!
# The certificate for five matrices: data and finite checks

The certificate writes `Q + R * S`, with `S` the sum of the products over distinct quintuples and
`R / Q = -625 / 24`, as an average of squares of words of length at most two around `1 - ∑ i, A i`
and around the `A k`. The two kernels of this average are given by frame features. Their values
are polynomials in `s = n - 5`; only the point `s = 0` is used, where `atZero` keeps the constant
coefficients. All checks are evaluated by the kernel.
-/

@[expose] public section

namespace AutoMath.RechtRe5Upper

open AutoMath.RechtReL7Core

/-- The kernel with every polynomial cut to its constant coefficient. -/
def atZero : IntTree → IntTree
  | .leaf => .leaf
  | .node k p l r => .node k [p.getD 0 0] (atZero l) (atZero r)

/-! ### The families -/

/-- The matrix of the family `0_0`. -/
def M0_0 : PMat := [[[6144000], [-4811782], [-2038234], [1013796]], [[-4811782], [12912000],
  [-7220606], [1111495]], [[-2038234], [-7220606], [10567460], [1266680]], [[1013796], [1111495],
  [1266680], [32441560]]]

/-- The family `0_0`. -/
def F0_0 : Fam := ⟨0, [⟨[], [(1, [])]⟩, ⟨[0], [(1, [])]⟩, ⟨[0, 0], [(1, [])]⟩, ⟨[0, 1], [(1,
  [])]⟩], [12], M0_0⟩

/-- The matrix of the family `0_1`. -/
def M0_1 : PMat := [[[16641900], [-7813878], [-8279325], [-2992140]], [[-7813878], [20200080],
  [2194320], [3543120]], [[-8279325], [2194320], [28446560], [11587400]], [[-2992140], [3543120],
  [11587400], [31028720]]]

/-- The family `0_1`. -/
def F0_1 : Fam := ⟨1, [⟨[0], [(1, [0])]⟩, ⟨[0, 0], [(1, [0])]⟩, ⟨[0, 1], [(1, [0])]⟩, ⟨[0, 1],
  [(1, [1])]⟩], [2], M0_1⟩

/-- The matrix of the family `0_2`. -/
def M0_2 : PMat := [[[1]]]

/-- The family `0_2`. -/
def F0_2 : Fam := ⟨2, [⟨[0, 1], [(1, [0, 1]), (1, [1, 0])]⟩], [20155775], M0_2⟩

/-- The matrix of the family `0_11`. -/
def M0_11 : PMat := [[[1]]]

/-- The family `0_11`. -/
def F0_11 : Fam := ⟨2, [⟨[0, 1], [(1, [0, 1]), (-1, [1, 0])]⟩], [128100], M0_11⟩

/-- The families with no marked letter. -/
def fams0 : List Fam := [F0_0, F0_1, F0_2, F0_11]

/-- The matrix of the family `1_0`. -/
def M1_0 : PMat := [[[15767564], [-20324148], [-9507928], [6882276], [-382963], [-16639354],
  [2172410], [-4157704]], [[-20324148], [52538400], [18097020], [-36389560], [-13143605],
  [178250], [-6533030], [-178800]], [[-9507928], [18097020], [23638800], [-3414000], [-28993625],
  [-12003600], [-4990800], [-11516400]], [[6882276], [-36389560], [-3414000], [37500900],
  [3011400], [5259400], [3834100], [-645800]], [[-382963], [-13143605], [-28993625], [3011400],
  [65231100], [29031950], [830500], [22648250]], [[-16639354], [178250], [-12003600], [5259400],
  [29031950], [68458800], [268500], [21572350]], [[2172410], [-6533030], [-4990800], [3834100],
  [830500], [268500], [12250800], [1744800]], [[-4157704], [-178800], [-11516400], [-645800],
  [22648250], [21572350], [1744800], [12662400]]]

/-- The family `1_0`. -/
def F1_0 : Fam := ⟨0, [⟨[], [(1, [])]⟩, ⟨[0], [(1, [])]⟩, ⟨[1], [(1, [])]⟩, ⟨[0, 0], [(1, [])]⟩,
  ⟨[0, 1], [(1, [])]⟩, ⟨[1, 0], [(1, [])]⟩, ⟨[1, 1], [(1, [])]⟩, ⟨[1, 2], [(1, [])]⟩], [12], M1_0⟩

/-- The matrix of the family `1_1`. -/
def M1_1 : PMat := [[[3133680], [-4246725], [-3916005], [-1213614], [93800], [-194220]],
  [[-4246725], [7994760], [6306330], [295260], [-1713280], [-110250]], [[-3916005], [6306330],
  [7779580], [182860], [-325430], [-1713280]], [[-1213614], [295260], [182860], [1683340],
  [182860], [295260]], [[93800], [-1713280], [-325430], [182860], [7716400], [6307200]],
  [[-194220], [-110250], [-1713280], [295260], [6307200], [7931580]]]

/-- The family `1_1`. -/
def F1_1 : Fam := ⟨1, [⟨[1], [(1, [0])]⟩, ⟨[0, 1], [(1, [1])]⟩, ⟨[1, 0], [(1, [0])]⟩, ⟨[1, 1],
  [(1, [0])]⟩, ⟨[1, 2], [(1, [0])]⟩, ⟨[1, 2], [(1, [1])]⟩], [30], M1_1⟩

/-- The matrix of the family `1_2`. -/
def M1_2 : PMat := [[[1]]]

/-- The family `1_2`. -/
def F1_2 : Fam := ⟨2, [⟨[1, 2], [(1, [0, 1]), (1, [1, 0])]⟩], [311550], M1_2⟩

/-- The matrix of the family `1_11`. -/
def M1_11 : PMat := [[[1]]]

/-- The family `1_11`. -/
def F1_11 : Fam := ⟨2, [⟨[1, 2], [(1, [0, 1]), (-1, [1, 0])]⟩], [320250], M1_11⟩

/-- The families with one marked letter. -/
def fams1 : List Fam := [F1_0, F1_1, F1_2, F1_11]

/-! ### The kernels -/

/-- The kernel with no marked letter. -/
def t0 : IntTree := .node 642 [-1419000, -11968560] (.node 80 [12165552] (.node 10 [12165552]
  (.node 8 [-57741384] (.node 1 [-57741384] (.node 0 [73728000] .leaf .leaf) .leaf) (.node 9
  [-24458808] .leaf .leaf)) (.node 66 [88376400] (.node 65 [421214400, 66567600] .leaf .leaf)
  (.node 72 [-24458808] .leaf .leaf))) (.node 531 [58423800] (.node 529 [-1419000, -11968560]
  (.node 522 [-107162700, -33117300] (.node 521 [-211669320, -31255512] .leaf .leaf) .leaf) (.node
  530 [-55391760] .leaf .leaf)) (.node 578 [-55391760] (.node 577 [-211669320, -31255512] .leaf
  .leaf) (.node 641 [-107162700, -33117300] .leaf .leaf)))) (.node 5131 [303087600, -48484760]
  (.node 4626 [46009200] (.node 4618 [36136800, 8777280] (.node 4617 [450010800, 80800320] (.node
  643 [58423800] .leaf .leaf) .leaf) (.node 4625 [63112800, 14172480] .leaf .leaf)) (.node 5129
  [36136800, 8777280] (.node 4627 [-7749600] .leaf .leaf) (.node 5130 [2221830000, 1049256120,
  162271000] .leaf .leaf))) (.node 5145 [-29996400, -113871800] (.node 5138 [63112800, 14172480]
  (.node 5137 [1483522800, 893806200, 160221400] .leaf .leaf) (.node 5139 [-29996400, -113871800]
  .leaf .leaf)) (.node 5147 [-7749600] (.node 5146 [354730800, -38156120] .leaf .leaf) (.node 5148
  [381190800] .leaf .leaf))))

/-- The kernel with one marked letter. -/
def t1 : IntTree := .node 4618 [36136800] (.node 577 [-436674720] (.node 72 [82587312] (.node 16
  [-114095136] (.node 8 [-243889776] (.node 1 [-243889776] (.node 0 [189210768] .leaf .leaf)
  (.node 2 [-114095136] .leaf .leaf)) (.node 10 [-4595556] (.node 9 [82587312] .leaf .leaf)
  .leaf)) (.node 19 [-49892448] (.node 18 [26068920] (.node 17 [-199672248] .leaf .leaf) .leaf)
  (.node 66 [217164240] (.node 65 [630460800] .leaf .leaf) .leaf))) (.node 152 [-49892448] (.node
  131 [95644800] (.node 129 [217164240] (.node 80 [-4595556] .leaf .leaf) (.node 130 [847728000,
  188020800] .leaf .leaf)) (.node 144 [26068920] (.node 136 [-199672248] .leaf .leaf) .leaf))
  (.node 529 [2139000] (.node 522 [-157723260] (.node 521 [-436674720] .leaf .leaf) .leaf) (.node
  531 [-2145600] (.node 530 [-78396360] .leaf .leaf) .leaf)))) (.node 1051 [12927240] (.node 1035
  [-93120000] (.node 643 [-93120000] (.node 641 [-157723260] (.node 578 [-40968000] .leaf .leaf)
  (.node 642 [-1112334000, -254803500] .leaf .leaf)) (.node 1034 [-1112334000, -254803500] (.node
  1033 [-40968000] .leaf .leaf) .leaf)) (.node 1043 [-109659600, 5628000] (.node 1042 [-278340120,
  -72816840] (.node 1041 [-848924100, -234960300] .leaf .leaf) .leaf) (.node 1050 [-178784400,
  -11653200] (.node 1049 [90917100] .leaf .leaf) .leaf))) (.node 1155 [12927240] (.node 1091
  [90917100] (.node 1089 [2139000] (.node 1052 [-132171600] .leaf .leaf) (.node 1090 [-848924100,
  -234960300] .leaf .leaf)) (.node 1154 [-278340120, -72816840] (.node 1153 [-78396360] .leaf
  .leaf) .leaf)) (.node 1219 [-178784400, -11653200] (.node 1218 [-109659600, 5628000] (.node 1217
  [-2145600] .leaf .leaf) .leaf) (.node 4617 [450010800] (.node 1220 [-132171600] .leaf .leaf)
  .leaf))))) (.node 9227 [-7749600] (.node 5148 [381190800] (.node 5137 [1483522800, 378379800]
  (.node 5129 [36136800] (.node 4626 [46009200] (.node 4625 [63112800] .leaf .leaf) (.node 4627
  [-7749600] .leaf .leaf)) (.node 5131 [303087600] (.node 5130 [2221830000, 479685600] .leaf
  .leaf) .leaf)) (.node 5145 [-29996400] (.node 5139 [-29996400, -102796800] (.node 5138
  [63112800, 17715600] .leaf .leaf) .leaf) (.node 5147 [-7749600] (.node 5146 [354730800,
  -6615000] .leaf .leaf) .leaf))) (.node 8729 [354730800] (.node 8721 [2221830000, 466774800]
  (.node 8714 [1483522800, 378379800] (.node 8713 [63112800] .leaf .leaf) (.node 8715 [-29996400]
  .leaf .leaf)) (.node 8723 [303087600, -19525800] (.node 8722 [36136800, 10971600] .leaf .leaf)
  .leaf)) (.node 8732 [381190800] (.node 8731 [-7749600] (.node 8730 [-29996400, -102796800] .leaf
  .leaf) .leaf) (.node 9226 [63112800, 17715600] (.node 9225 [46009200] .leaf .leaf) .leaf))))
  (.node 9746 [36136800, 10971600] (.node 9244 [-7749600] (.node 9241 [-7749600] (.node 9234
  [450010800, 101000400] (.node 9233 [36136800, 10971600] .leaf .leaf) (.node 9235 [36136800,
  10971600] .leaf .leaf)) (.node 9243 [46009200] (.node 9242 [63112800, 17715600] .leaf .leaf)
  .leaf)) (.node 9739 [354730800, -6615000] (.node 9738 [-29996400, -102796800] (.node 9737
  [-7749600] .leaf .leaf) .leaf) (.node 9745 [303087600, -19525800] (.node 9740 [381190800] .leaf
  .leaf) .leaf))) (.node 9756 [-29996400, 378501600] (.node 9753 [-29996400, -102796800] (.node
  9748 [303087600, 457929600] (.node 9747 [2221830000, 954042000, 5054400] .leaf .leaf) .leaf)
  (.node 9755 [63112800, 17715600] (.node 9754 [1483522800, 756655200, -69600] .leaf .leaf)
  .leaf)) (.node 9763 [354730800, 470840400] (.node 9762 [-29996400, 378501600] (.node 9761
  [381190800] .leaf .leaf) .leaf) (.node 9765 [-1538809200] (.node 9764 [-7749600] .leaf .leaf)
  .leaf)))))

/-! ### The checks -/

theorem sdd0_0 : ∃ T, checkSDD 4 (coefMat 0 M0_0) T = true := ⟨[[20, 0, 0, 0], [16, 6, 0, 0], [14,
  4, 6, 0], [-2, 0, 0, 3]], by decide +kernel⟩

theorem sdd0_1 : ∃ T, checkSDD 4 (coefMat 0 M0_1) T = true := ⟨[[4, 0, 0, 0], [2, 4, 0, 0], [1, 0,
  3, 0], [0, 0, -1, 3]], by decide +kernel⟩

theorem sdd0_2 : ∃ T, checkSDD 1 (coefMat 0 M0_2) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd0_11 : ∃ T, checkSDD 1 (coefMat 0 M0_11) T = true := ⟨[[1]], by decide +kernel⟩

theorem famsCheck0 : famsCheck 0 5 fams0 = true := by decide +kernel

theorem star0 : StarOk t0 [1] fams0 5 0 2 := by
  unfold StarOk
  decide +kernel

/-- A vector in the kernel of the matrix. It belongs to the point `A i = 1 / 5`. -/
def y1_0 : List ZPoly := [[25], [5], [20], [1], [4], [4], [4], [12]]

theorem ker1_0 : kerCheck 8 M1_0 y1_0 = true := by decide +kernel

theorem sdd1_0 : ∃ T, checkSDD 7 (coefMat 0 (minorMat M1_0)) T = true := ⟨[[28, 0, 0, 0, 0, 0, 0],
  [-32, 12, 0, 0, 0, 0, 0], [22, 0, 6, 0, 0, 0, 0], [0, 4, -2, 8, 0, 0, 0], [3, -2, -2, 2, 6, 0,
  0], [0, 4, -4, 0, 0, 8, 0], [-32, 8, 8, -16, -12, 0, 8]], by decide +kernel⟩

theorem sdd1_1 : ∃ T, checkSDD 6 (coefMat 0 M1_1) T = true := ⟨[[36, 0, 0, 0, 0, 0], [18, 18, 0,
  0, 0, 0], [3, -18, 3, 0, 0, 0], [22, 0, 0, 6, 0, 0], [7, 17, -1, 0, 5, 0], [-5, -17, 2, 0, -4,
  3]], by decide +kernel⟩

theorem sdd1_2 : ∃ T, checkSDD 1 (coefMat 0 M1_2) T = true := ⟨[[1]], by decide +kernel⟩

theorem sdd1_11 : ∃ T, checkSDD 1 (coefMat 0 M1_11) T = true := ⟨[[1]], by decide +kernel⟩

theorem famsCheck1 : famsCheck 1 5 fams1 = true := by decide +kernel

theorem star1 : StarOk t1 [1] fams1 5 1 2 := by
  unfold StarOk
  decide +kernel

theorem words : WordsOk (atZero t0) (atZero t1) 2 5 [73728000] [-1920000000] := by
  unfold WordsOk
  decide +kernel

end AutoMath.RechtRe5Upper
