module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import AutoMath.RechtRe7.CounterexampleData
public import AutoMath.RechtRe7.CounterexampleRecursion

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Failure of the upper bound for seven and eight matrices

In both examples the average of the matrices is `1`, and the first diagonal entry of the average
over distinct septuples is larger than `1`. It is computed by recursion on subsets of the indices.

* `n = 7`, `d = 3`: the identity and the six matrices `3/2 * v * vᴴ` for the states of spin one with
  extreme weight along the coordinate axes. The entry is `81/80`.
* `n = 8`, `d = 9`: eight real matrices `A j / 300`, where the `A j` are positive definite integer
  matrices with sum `2400`. The entry is approximately `1.0133`.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace AutoMath.RechtRe7

open RechtReL7Core (Mat IntTree entry dot dot_eq checkSDD checkSDD_sound)

/-- The number that encodes a list of indices. -/
def key {n : ℕ} (l : List (Fin n)) : ℕ := l.foldr (fun j c => 2 ^ j.val + c) 0

/-! ### Seven matrices -/

/-- The six vectors in dimension three. -/
def spin : Fin 6 → Fin 3 → GaussianInt :=
  ![![1, ⟨0, 1⟩, 0], ![1, ⟨0, -1⟩, 0], ![0, 1, ⟨0, 1⟩], ![0, 1, ⟨0, -1⟩], ![⟨0, 1⟩, 0, 1],
    ![⟨0, -1⟩, 0, 1]]

/-- Twice the seven matrices of the first example. -/
def octa (j : Fin 7) : Matrix (Fin 3) (Fin 3) GaussianInt :=
  if h : j.val < 6 then 3 • Matrix.vecMulVec (spin ⟨j, h⟩) (star (spin ⟨j, h⟩)) else 2 • 1

/-- The table of sums for `octa`; every row lists real and imaginary parts. -/
noncomputable def octaTab : IntTree :=
.node 64 [2, 0, 0, 0, 0, 0] (.node 32 [3, 0, 0, 0, 0, 3] (.node 16 [3, 0, 0, 0, 0, -3] (.node 8
  [0, 0, 0, 0, 0, 0] (.node 4 [0, 0, 0, 0, 0, 0] (.node 2 [3, 0, 0, -3, 0, 0] (.node 1 [3, 0, 0,
  3, 0, 0] (.node 0 [1, 0, 0, 0, 0, 0] .leaf .leaf) .leaf) (.node 3 [0, 0, 0, 0, 0, 0] .leaf
  .leaf)) (.node 6 [0, 0, 0, -9, 9, 0] (.node 5 [0, 0, 0, 9, -9, 0] .leaf .leaf) (.node 7 [-54, 0,
  0, 0, 0, 0] .leaf .leaf))) (.node 12 [0, 0, 0, 0, 0, 0] (.node 10 [0, 0, 0, -9, -9, 0] (.node 9
  [0, 0, 0, 9, 9, 0] .leaf .leaf) (.node 11 [-54, 0, 0, 0, 0, 0] .leaf .leaf)) (.node 14 [0, 0, 0,
  0, 0, 0] (.node 13 [0, 0, 0, 0, 0, 0] .leaf .leaf) (.node 15 [0, 0, 0, 0, 0, 0] .leaf .leaf))))
  (.node 24 [0, 0, 9, 0, 0, -9] (.node 20 [0, 0, -9, 0, 0, -9] (.node 18 [18, 0, 0, -9, 0, -9]
  (.node 17 [18, 0, 0, 9, 0, -9] .leaf .leaf) (.node 19 [54, 0, 0, 0, 0, 0] .leaf .leaf)) (.node
  22 [0, 0, -54, -27, 54, -27] (.node 21 [0, 0, -54, 27, -54, -27] .leaf .leaf) (.node 23 [-324,
  0, -324, 0, 0, 162] .leaf .leaf))) (.node 28 [0, 0, 0, 0, 0, 0] (.node 26 [0, 0, 54, -27, -54,
  -27] (.node 25 [0, 0, 54, 27, 54, -27] .leaf .leaf) (.node 27 [-324, 0, 324, 0, 0, 162] .leaf
  .leaf)) (.node 30 [0, 0, 0, 162, 0, 162] (.node 29 [0, 0, 0, -162, 0, 162] .leaf .leaf) (.node
  31 [972, 0, 0, 0, 0, 2916] .leaf .leaf))))) (.node 48 [0, 0, 0, 0, 0, 0] (.node 40 [0, 0, -9, 0,
  0, 9] (.node 36 [0, 0, 9, 0, 0, 9] (.node 34 [18, 0, 0, -9, 0, 9] (.node 33 [18, 0, 0, 9, 0, 9]
  .leaf .leaf) (.node 35 [54, 0, 0, 0, 0, 0] .leaf .leaf)) (.node 38 [0, 0, 54, -27, 54, 27]
  (.node 37 [0, 0, 54, 27, -54, 27] .leaf .leaf) (.node 39 [-324, 0, 324, 0, 0, -162] .leaf
  .leaf))) (.node 44 [0, 0, 0, 0, 0, 0] (.node 42 [0, 0, -54, -27, -54, 27] (.node 41 [0, 0, -54,
  27, 54, 27] .leaf .leaf) (.node 43 [-324, 0, -324, 0, 0, -162] .leaf .leaf)) (.node 46 [0, 0, 0,
  162, 0, -162] (.node 45 [0, 0, 0, -162, 0, -162] .leaf .leaf) (.node 47 [972, 0, 0, 0, 0, -2916]
  .leaf .leaf)))) (.node 56 [-54, 0, 0, 0, 0, 0] (.node 52 [-54, 0, 0, 0, 0, 0] (.node 50 [54, 0,
  0, 0, 0, 0] (.node 49 [54, 0, 0, 0, 0, 0] .leaf .leaf) (.node 51 [648, 0, 0, 0, 0, 0] .leaf
  .leaf)) (.node 54 [-324, 0, 0, 162, 324, 0] (.node 53 [-324, 0, 0, -162, -324, 0] .leaf .leaf)
  (.node 55 [-1944, 0, 0, 0, 0, 0] .leaf .leaf))) (.node 60 [0, 0, 0, 0, 0, 0] (.node 58 [-324, 0,
  0, 162, -324, 0] (.node 57 [-324, 0, 0, -162, 324, 0] .leaf .leaf) (.node 59 [-1944, 0, 0, 0, 0,
  0] .leaf .leaf)) (.node 62 [972, 0, 0, 2916, 0, 0] (.node 61 [972, 0, 0, -2916, 0, 0] .leaf
  .leaf) (.node 63 [46656, 0, 0, 0, 0, 0] .leaf .leaf)))))) (.node 96 [12, 0, 0, 0, 0, 12] (.node
  80 [12, 0, 0, 0, 0, -12] (.node 72 [0, 0, 0, 0, 0, 0] (.node 68 [0, 0, 0, 0, 0, 0] (.node 66
  [12, 0, 0, -12, 0, 0] (.node 65 [12, 0, 0, 12, 0, 0] .leaf .leaf) (.node 67 [0, 0, 0, 0, 0, 0]
  .leaf .leaf)) (.node 70 [0, 0, 0, -54, 54, 0] (.node 69 [0, 0, 0, 54, -54, 0] .leaf .leaf)
  (.node 71 [-432, 0, 0, 0, 0, 0] .leaf .leaf))) (.node 76 [0, 0, 0, 0, 0, 0] (.node 74 [0, 0, 0,
  -54, -54, 0] (.node 73 [0, 0, 0, 54, 54, 0] .leaf .leaf) (.node 75 [-432, 0, 0, 0, 0, 0] .leaf
  .leaf)) (.node 78 [0, 0, 0, 0, 0, 0] (.node 77 [0, 0, 0, 0, 0, 0] .leaf .leaf) (.node 79 [0, 0,
  0, 0, 0, 0] .leaf .leaf)))) (.node 88 [0, 0, 54, 0, 0, -54] (.node 84 [0, 0, -54, 0, 0, -54]
  (.node 82 [108, 0, 0, -54, 0, -54] (.node 81 [108, 0, 0, 54, 0, -54] .leaf .leaf) (.node 83
  [432, 0, 0, 0, 0, 0] .leaf .leaf)) (.node 86 [0, 0, -432, -216, 432, -216] (.node 85 [0, 0,
  -432, 216, -432, -216] .leaf .leaf) (.node 87 [-3240, 0, -3240, 0, 0, 1620] .leaf .leaf)))
  (.node 92 [0, 0, 0, 0, 0, 0] (.node 90 [0, 0, 432, -216, -432, -216] (.node 89 [0, 0, 432, 216,
  432, -216] .leaf .leaf) (.node 91 [-3240, 0, 3240, 0, 0, 1620] .leaf .leaf)) (.node 94 [0, 0, 0,
  1620, 0, 1620] (.node 93 [0, 0, 0, -1620, 0, 1620] .leaf .leaf) (.node 95 [11664, 0, 0, 0, 0,
  34992] .leaf .leaf))))) (.node 112 [0, 0, 0, 0, 0, 0] (.node 104 [0, 0, -54, 0, 0, 54] (.node
  100 [0, 0, 54, 0, 0, 54] (.node 98 [108, 0, 0, -54, 0, 54] (.node 97 [108, 0, 0, 54, 0, 54]
  .leaf .leaf) (.node 99 [432, 0, 0, 0, 0, 0] .leaf .leaf)) (.node 102 [0, 0, 432, -216, 432, 216]
  (.node 101 [0, 0, 432, 216, -432, 216] .leaf .leaf) (.node 103 [-3240, 0, 3240, 0, 0, -1620]
  .leaf .leaf))) (.node 108 [0, 0, 0, 0, 0, 0] (.node 106 [0, 0, -432, -216, -432, 216] (.node 105
  [0, 0, -432, 216, 432, 216] .leaf .leaf) (.node 107 [-3240, 0, -3240, 0, 0, -1620] .leaf .leaf))
  (.node 110 [0, 0, 0, 1620, 0, -1620] (.node 109 [0, 0, 0, -1620, 0, -1620] .leaf .leaf) (.node
  111 [11664, 0, 0, 0, 0, -34992] .leaf .leaf)))) (.node 120 [-432, 0, 0, 0, 0, 0] (.node 116
  [-432, 0, 0, 0, 0, 0] (.node 114 [432, 0, 0, 0, 0, 0] (.node 113 [432, 0, 0, 0, 0, 0] .leaf
  .leaf) (.node 115 [6480, 0, 0, 0, 0, 0] .leaf .leaf)) (.node 118 [-3240, 0, 0, 1620, 3240, 0]
  (.node 117 [-3240, 0, 0, -1620, -3240, 0] .leaf .leaf) (.node 119 [-23328, 0, 0, 0, 0, 0] .leaf
  .leaf))) (.node 124 [0, 0, 0, 0, 0, 0] (.node 122 [-3240, 0, 0, 1620, -3240, 0] (.node 121
  [-3240, 0, 0, -1620, 3240, 0] .leaf .leaf) (.node 123 [-23328, 0, 0, 0, 0, 0] .leaf .leaf))
  (.node 126 [11664, 0, 0, 34992, 0, 0] (.node 125 [11664, 0, 0, -34992, 0, 0] .leaf .leaf) (.node
  127 [653184, 0, 0, 0, 0, 0] .leaf .leaf))))))

/-- The table as a function. -/
noncomputable def octaVal (l : List (Fin 7)) (a : Fin 3) : GaussianInt :=
  ⟨(octaTab.find (key l)).getD (2 * a) 0, (octaTab.find (key l)).getD (2 * a + 1) 0⟩

theorem octa_sum : ∑ j, octa j = Matrix.diagonal fun _ => ((14 : ℤ) : GaussianInt) := by
  decide +kernel

theorem octaVal_zero : ∀ l ∈ (List.finRange 7).sublists, l.length = 0 →
    octaVal l = Pi.single 0 1 := by
  decide +kernel

theorem octaVal_succ : ∀ l ∈ (List.finRange 7).sublists, 0 < l.length → ∀ a,
    octaVal l a = (l.map fun j => (octa j).mulVec (octaVal (l.erase j)) a).sum := by
  decide +kernel

theorem octaVal_top : octaVal (List.finRange 7) 0 = (653184 : ℤ) := by
  decide +kernel

theorem octa_posSemidef (j : Fin 7) :
    ((2 : ℝ)⁻¹ • GaussianInt.toComplex.mapMatrix (octa j)).PosSemidef := by
  refine Matrix.PosSemidef.smul ?_ (by norm_num)
  rw [octa]
  split_ifs with h
  · have e : GaussianInt.toComplex.mapMatrix
        (3 • Matrix.vecMulVec (spin ⟨j, h⟩) (star (spin ⟨j, h⟩))) =
          (3 : ℝ) • Matrix.vecMulVec (fun a => GaussianInt.toComplex (spin ⟨j, h⟩ a))
            (star fun a => GaussianInt.toComplex (spin ⟨j, h⟩ a)) := by
      rw [map_nsmul]
      ext a b
      simp [Matrix.vecMulVec_apply, GaussianInt.toComplex_star]
    rw [e]
    exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num)
  · rw [map_nsmul, map_one]
    exact Matrix.PosSemidef.one.smul (Nat.zero_le 2)

theorem avgAll_octa :
    avgAll 7 3 (fun j => (2 : ℝ)⁻¹ • GaussianInt.toComplex.mapMatrix (octa j)) = 1 := by
  simp only [avgAll, ← smul_sum, ← map_sum, octa_sum, smul_smul]
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_eq,
      map_intCast, Matrix.one_apply_eq]
    norm_num
  · simp [Matrix.diagonal, hab]

theorem wordSum_octa : wordSum octa (Pi.single 0 1) 7 univ 0 = (653184 : ℤ) := by
  have h := wordSum_eq_of_table octa _ octaVal 0 octaVal_zero octaVal_succ 7 (List.finRange 7)
    (List.mem_sublists.mpr (List.Sublist.refl _)) (by simp)
  rw [List.toFinset_finRange] at h
  rw [h, octaVal_top]

/-- The upper bound fails for `n = 7` in every dimension `d ≥ 3`. -/
theorem not_upper_seven {d : ℕ} (hd : 3 ≤ d) : ¬ RechtRe7UpperHolds 7 d := by
  refine not_upper_of_entry hd octa_posSemidef avgAll_octa 0 (w := 81 / 80) ?_ (by norm_num)
  rw [avgDistinct7_apply, wordSum_octa, map_intCast]
  norm_num [Nat.descFactorial]

/-! ### Eight matrices -/

/-- The eight integer matrices. -/
noncomputable def eight (j : Fin 8) : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun a b => entry (eightA.getD j []) a b

/-- The table as a function. -/
noncomputable def eightVal (l : List (Fin 8)) (a : Fin 9) : ℤ := (eightTab.find (key l)).getD a 0

theorem eight_sum : ∑ j, eight j = Matrix.diagonal fun _ => 2400 := by
  decide +kernel

theorem eight_rows : ∀ (j : Fin 8) (a : Fin 9), ((eightA.getD j []).getD a []).length ≤ 9 := by
  decide +kernel

theorem eight_sdd : ∀ j : Fin 8, checkSDD 9 (eightA.getD j []) (eightT.getD j []) = true := by
  decide +kernel

theorem eightVal_zero : ∀ l ∈ (List.finRange 8).sublists, l.length = 1 →
    eightVal l = Pi.single 0 1 := by
  decide +kernel

/-- The recursion for the table at one list of indices. -/
def EightStep (l : List (Fin 8)) : Prop :=
  1 < l.length → ∀ a : Fin 9, (eightTab.find (key l)).getD a 0 = (l.map fun j : Fin 8 =>
    dot ((eightA.getD j []).getD a []) (eightTab.find (key (l.erase j)))).sum

noncomputable instance : DecidablePred EightStep := fun l => by
  unfold EightStep
  infer_instance

/-- One of eight parts of the list of all index sets. -/
def eightPart (c : ℕ) : List (List (Fin 8)) := ((List.finRange 8).sublists.drop (32 * c)).take 32

theorem eightStep_0 : ∀ l ∈ eightPart 0, EightStep l := by
  decide +kernel

theorem eightStep_1 : ∀ l ∈ eightPart 1, EightStep l := by
  decide +kernel

theorem eightStep_2 : ∀ l ∈ eightPart 2, EightStep l := by
  decide +kernel

theorem eightStep_3 : ∀ l ∈ eightPart 3, EightStep l := by
  decide +kernel

theorem eightStep_4 : ∀ l ∈ eightPart 4, EightStep l := by
  decide +kernel

theorem eightStep_5 : ∀ l ∈ eightPart 5, EightStep l := by
  decide +kernel

theorem eightStep_6 : ∀ l ∈ eightPart 6, EightStep l := by
  decide +kernel

theorem eightStep_7 : ∀ l ∈ eightPart 7, EightStep l := by
  decide +kernel

theorem eightParts : (List.finRange 8).sublists = eightPart 0 ++ eightPart 1 ++ eightPart 2 ++
    eightPart 3 ++ eightPart 4 ++ eightPart 5 ++ eightPart 6 ++ eightPart 7 := by
  decide +kernel

theorem eightTab_succ : ∀ l ∈ (List.finRange 8).sublists, EightStep l := by
  intro l hl
  rw [eightParts] at hl
  simp only [List.mem_append] at hl
  obtain ((((((h | h) | h) | h) | h) | h) | h) | h := hl
  · exact eightStep_0 l h
  · exact eightStep_1 l h
  · exact eightStep_2 l h
  · exact eightStep_3 l h
  · exact eightStep_4 l h
  · exact eightStep_5 l h
  · exact eightStep_6 l h
  · exact eightStep_7 l h

theorem eightVal_top : eightVal (List.finRange 8) 0 = 8935688267494332228156 := by
  decide +kernel

theorem eight_posSemidef (j : Fin 8) :
    ((300 : ℝ)⁻¹ • (Int.castRingHom ℂ).mapMatrix (eight j)).PosSemidef := by
  refine Matrix.PosSemidef.smul ?_ (by norm_num)
  have h := checkSDD_sound (eight_sdd j) (Matrix.PosSemidef.one (n := Fin 9) (R := ℂ))
    fun a => Matrix.single 0 a 1
  have e : (Int.castRingHom ℂ).mapMatrix (eight j) = ∑ a : Fin 9, ∑ b : Fin 9,
      (entry (eightA.getD j []) a b : ℝ) •
        ((Matrix.single 0 a 1)ᴴ * (1 : Mat 9) * Matrix.single 0 b 1) := by
    ext x y
    simp [Matrix.sum_apply, Matrix.single_apply, eight, ite_and]
  rw [e]
  exact h

theorem avgAll_eight :
    avgAll 8 9 (fun j => (300 : ℝ)⁻¹ • (Int.castRingHom ℂ).mapMatrix (eight j)) = 1 := by
  simp only [avgAll, ← smul_sum, ← map_sum, eight_sum, smul_smul]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [Matrix.diagonal]
    norm_num
  · simp [Matrix.diagonal, hab]

theorem eightVal_succ : ∀ l ∈ (List.finRange 8).sublists, 1 < l.length → ∀ a,
    eightVal l a = (l.map fun j => (eight j).mulVec (eightVal (l.erase j)) a).sum := by
  intro l hl hl1 a
  rw [eightVal, eightTab_succ l hl hl1 a]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [dot_eq _ _ 9 (eight_rows j a), sum_range]
  rfl

theorem wordSum_eight : wordSum eight (Pi.single 0 1) 7 univ 0 = 8935688267494332228156 := by
  have h := wordSum_eq_of_table eight _ eightVal 1 eightVal_zero eightVal_succ 7 (List.finRange 8)
    (List.mem_sublists.mpr (List.Sublist.refl _)) (by simp)
  rw [List.toFinset_finRange] at h
  rw [h, eightVal_top]

/-- The upper bound fails for `n = 8` in every dimension `d ≥ 9`. -/
theorem not_upper_eight {d : ℕ} (hd : 9 ≤ d) : ¬ RechtRe7UpperHolds 8 d := by
  refine not_upper_of_entry hd eight_posSemidef avgAll_eight 0
    (w := (Nat.descFactorial 8 7 : ℝ)⁻¹ * (300 : ℝ)⁻¹ ^ 7 * 8935688267494332228156) ?_ ?_
  · rw [avgDistinct7_apply, wordSum_eight]
    push_cast
    rfl
  · norm_num [Nat.descFactorial]

end AutoMath.RechtRe7
