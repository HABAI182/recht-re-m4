module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import AutoMath.RechtRe6.Bounds

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Failure for six and seven matrices

In all three examples the average of the matrices is `1`.

* `n = 6`, `d = 2`: six rank-one matrices `v * vᴴ`, where the six lines form an octahedron on the
  Bloch sphere. The average over distinct sextuples is `-16/15`.
* `n = 6`, `d = 3`: six matrices `3/2 * v * vᴴ` for the states of spin one with extreme weight along
  the coordinate axes. The average over distinct sextuples is `81/80`.
* `n = 7`, `d = 7`: seven real matrices that are permuted among themselves by the simultaneous
  permutations of rows and columns. The sum of all entries of a word is therefore the same for all
  sextuples of distinct indices, and one word determines the quadratic form of the average at the
  all-ones vector. Its value is `-15939/15625` times the squared length of that vector.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace AutoMath.RechtRe6

open RechtReL7Core (Mat distinctSum distinctMean)

/-! ### Six matrices of rank one -/

section RankOne

variable {m : ℕ}

/-- The rank-one matrix `v i * (v i)ᴴ` over the Gaussian integers. -/
def gau (v : Fin 6 → Fin m → GaussianInt) (i : Fin 6) : Matrix (Fin m) (Fin m) GaussianInt :=
  Matrix.vecMulVec (v i) (star (v i))

/-- The same matrix over `ℂ`, multiplied by a real number. -/
noncomputable def oct (c : ℝ) (v : Fin 6 → Fin m → GaussianInt) (i : Fin 6) : Mat m :=
  c • GaussianInt.toComplex.mapMatrix (gau v i)

/-- The product of the five consecutive inner products along a word of length six. -/
def chain (v : Fin 6 → Fin m → GaussianInt) (t : Fin 6 → Fin 6) : GaussianInt :=
  (star (v (t 0)) ⬝ᵥ v (t 1)) * (star (v (t 1)) ⬝ᵥ v (t 2)) * (star (v (t 2)) ⬝ᵥ v (t 3)) *
    (star (v (t 3)) ⬝ᵥ v (t 4)) * (star (v (t 4)) ⬝ᵥ v (t 5))

theorem gau_prod (v : Fin 6 → Fin m → GaussianInt) (t : Fin 6 → Fin 6) :
    gau v (t 0) * gau v (t 1) * gau v (t 2) * gau v (t 3) * gau v (t 4) * gau v (t 5) =
      Matrix.vecMulVec (v (t 0)) (chain v t • star (v (t 5))) := by
  simp only [gau, Matrix.vecMulVec_mul_vecMulVec, smul_dotProduct, chain, smul_eq_mul]

theorem oct_posSemidef {c : ℝ} (hc : 0 ≤ c) (v : Fin 6 → Fin m → GaussianInt) (i : Fin 6) :
    (oct c v i).PosSemidef := by
  have h : GaussianInt.toComplex.mapMatrix (gau v i) =
      Matrix.vecMulVec (fun a => GaussianInt.toComplex (v i a))
        (star fun a => GaussianInt.toComplex (v i a)) := by
    ext a b
    simp [gau, Matrix.vecMulVec_apply, GaussianInt.toComplex_star]
  rw [oct, h]
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul hc

theorem map_diagonal (w : ℤ) : GaussianInt.toComplex.mapMatrix
    (Matrix.diagonal fun _ : Fin m => (w : GaussianInt)) = (w : ℝ) • (1 : Mat m) := by
  ext a b
  by_cases h : a = b <;> simp [Matrix.diagonal, h]

theorem avgAll_oct {c : ℝ} {v : Fin 6 → Fin m → GaussianInt} {s : ℤ}
    (h : ∑ i, gau v i = Matrix.diagonal fun _ => (s : GaussianInt)) (hs : c * s = 6) :
    avgAll 6 m (oct c v) = 1 := by
  simp only [avgAll, oct, ← smul_sum, ← map_sum, h, map_diagonal, smul_smul]
  rw [hs]
  norm_num

theorem avgDistinct6_oct {c : ℝ} {v : Fin 6 → Fin m → GaussianInt} {w : ℤ}
    (h : ∑ e : Equiv.Perm (Fin 6), Matrix.vecMulVec (v (e 0)) (chain v e • star (v (e 5))) =
      Matrix.diagonal fun _ => (w : GaussianInt)) :
    avgDistinct6 6 m (oct c v) = (c ^ 6 * w / 720) • 1 := by
  have e1 : ∀ t : Fin 6 → Fin 6, (List.ofFn fun i => oct c v (t i)).prod =
      c ^ 6 • GaussianInt.toComplex.mapMatrix
        (Matrix.vecMulVec (v (t 0)) (chain v t • star (v (t 5)))) := by
    intro t
    rw [prod_six, ← gau_prod]
    simp only [oct, map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  have e2 : distinctSum 6 (oct c v) = (c ^ 6 * w) • 1 := by
    rw [mul_smul, ← map_diagonal, ← h, map_sum, smul_sum]
    refine (Fintype.sum_bijective (fun e : Equiv.Perm (Fin 6) => e.toEmbedding)
      ⟨fun a b hab => Equiv.ext fun x => DFunLike.congr_fun hab x, fun f =>
        ⟨f.equivOfFiniteSelfEmbedding, f.toEmbedding_equivOfFiniteSelfEmbedding⟩⟩
      _ _ fun e => ?_).symm
    exact (e1 e).symm
  rw [avgDistinct6_eq, distinctMean, e2, smul_smul]
  congr 1
  norm_num [Nat.descFactorial]
  ring

end RankOne

/-- The six vectors in dimension two. -/
def bloch : Fin 6 → Fin 2 → GaussianInt :=
  ![![⟨1, 1⟩, 0], ![0, ⟨1, 1⟩], ![1, 1], ![1, -1], ![1, ⟨0, 1⟩], ![1, ⟨0, -1⟩]]

/-- The six vectors in dimension three. -/
def spin : Fin 6 → Fin 3 → GaussianInt :=
  ![![1, ⟨0, 1⟩, 0], ![1, ⟨0, -1⟩, 0], ![0, 1, ⟨0, 1⟩], ![0, 1, ⟨0, -1⟩], ![⟨0, 1⟩, 0, 1],
    ![⟨0, -1⟩, 0, 1]]

theorem bloch_sum : ∑ i, gau bloch i = Matrix.diagonal fun _ => ((6 : ℤ) : GaussianInt) := by
  decide +kernel

theorem spin_sum : ∑ i, gau spin i = Matrix.diagonal fun _ => ((4 : ℤ) : GaussianInt) := by
  decide +kernel

theorem bloch_perm : ∑ e : Equiv.Perm (Fin 6),
    Matrix.vecMulVec (bloch (e 0)) (chain bloch e • star (bloch (e 5))) =
      Matrix.diagonal fun _ => ((-768 : ℤ) : GaussianInt) := by
  decide +kernel

theorem spin_perm : ∑ e : Equiv.Perm (Fin 6),
    Matrix.vecMulVec (spin (e 0)) (chain spin e • star (spin (e 5))) =
      Matrix.diagonal fun _ => ((64 : ℤ) : GaussianInt) := by
  decide +kernel

theorem avgDistinct6_bloch : avgDistinct6 6 2 (oct 1 bloch) = (-(16 / 15) : ℝ) • 1 := by
  rw [avgDistinct6_oct bloch_perm]
  norm_num

theorem avgDistinct6_spin : avgDistinct6 6 3 (oct (3 / 2) spin) = (81 / 80 : ℝ) • 1 := by
  rw [avgDistinct6_oct spin_perm]
  norm_num

/-- The lower bound fails for `n = 6` in every dimension `d ≥ 2`. -/
theorem not_lower_six {d : ℕ} (hd : 2 ≤ d) : ¬ RechtRe6LowerHolds 6 d := by
  intro H
  have h := lower_mono (by norm_num) hd H (oct 1 bloch) (oct_posSemidef zero_le_one bloch)
  rw [avgAll_oct bloch_sum (by norm_num), avgDistinct6_bloch, CStarRing.norm_one, one_pow,
    ← add_smul] at h
  have h0 := h.diag_nonneg (i := 0)
  rw [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one,
    Complex.zero_le_real] at h0
  norm_num at h0

/-- The upper bound fails for `n = 6` in every dimension `d ≥ 3`. -/
theorem not_upper_six {d : ℕ} (hd : 3 ≤ d) : ¬ RechtRe6UpperHolds 6 d := by
  intro H
  have h := upper_mono (by norm_num) hd H (oct (3 / 2) spin) (oct_posSemidef (by norm_num) spin)
  rw [avgAll_oct spin_sum (by norm_num), avgDistinct6_spin, CStarRing.norm_one, one_pow,
    ← sub_smul] at h
  have h0 := h.diag_nonneg (i := 0)
  rw [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one,
    Complex.zero_le_real] at h0
  norm_num at h0

/-! ### Seven matrices with permutation symmetry -/

/-- The integer matrices `35 * B j`. With the `j`-th unit vector `e`, the all-ones vector `u` and
`J = u * uᵀ`, this is `35 + 14 * (u * eᵀ + e * uᵀ) - 4 * J`. -/
def M (j : Fin 7) : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun a b =>
    if a = b then if a = j then 59 else 31 else if a = j ∨ b = j then 10 else -4

/-- The seven matrices of the example. -/
noncomputable def B (j : Fin 7) : Mat 7 := (35 : ℝ)⁻¹ • (Int.castRingHom ℂ).mapMatrix (M j)

theorem M_perm (σ : Equiv.Perm (Fin 7)) (j : Fin 7) : (M (σ j)).submatrix σ σ = M j := by
  ext a b
  simp only [M, Matrix.submatrix_apply, Matrix.of_apply, σ.injective.eq_iff]

theorem M_zero_posSemidef : ((Int.castRingHom ℝ).mapMatrix (M 0)).PosSemidef := by
  have ht : (M 0)ᵀ = M 0 := by decide +kernel
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (congrArg (Int.castRingHom ℝ).mapMatrix ht) fun x => ?_
  have h : star x ⬝ᵥ ((Int.castRingHom ℝ).mapMatrix (M 0)).mulVec x = 59 * x 0 ^ 2 +
      20 * x 0 * (x 1 + x 2 + x 3 + x 4 + x 5 + x 6) +
      35 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2) -
      4 * (x 1 + x 2 + x 3 + x 4 + x 5 + x 6) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, M]
    ring
  rw [h]
  nlinarith [sq_nonneg (59 * x 0 + 10 * (x 1 + x 2 + x 3 + x 4 + x 5 + x 6)),
    sq_nonneg (x 1 + x 2 + x 3 + x 4 + x 5 + x 6), sq_nonneg (x 1 - x 2), sq_nonneg (x 1 - x 3),
    sq_nonneg (x 1 - x 4), sq_nonneg (x 1 - x 5), sq_nonneg (x 1 - x 6), sq_nonneg (x 2 - x 3),
    sq_nonneg (x 2 - x 4), sq_nonneg (x 2 - x 5), sq_nonneg (x 2 - x 6), sq_nonneg (x 3 - x 4),
    sq_nonneg (x 3 - x 5), sq_nonneg (x 3 - x 6), sq_nonneg (x 4 - x 5), sq_nonneg (x 4 - x 6),
    sq_nonneg (x 5 - x 6)]

open scoped MatrixOrder in
theorem B_posSemidef (j : Fin 7) : (B j).PosSemidef := by
  have h0 : ((Int.castRingHom ℂ).mapMatrix (M 0)).PosSemidef := by
    obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp M_zero_posSemidef.nonneg
    have e : (Int.castRingHom ℂ).mapMatrix (M 0) =
        (Complex.ofRealHom.mapMatrix X)ᴴ * Complex.ofRealHom.mapMatrix X := by
      have e1 : (Complex.ofRealHom.mapMatrix X)ᴴ = Complex.ofRealHom.mapMatrix (star X) := by
        ext a b
        simp [Matrix.star_eq_conjTranspose]
      rw [e1, ← map_mul, ← hX]
      ext a b
      simp
    rw [e]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have h := M_perm (Equiv.swap 0 j) j
  rw [Equiv.swap_apply_right] at h
  rw [B, ← h]
  exact (h0.submatrix _).smul (by norm_num)

theorem avgAll_B : avgAll 7 7 B = 1 := by
  have h : ∑ j, M j = Matrix.diagonal fun _ => 245 := by decide +kernel
  simp only [avgAll, B, ← smul_sum, ← map_sum, h, smul_smul]
  ext a b
  by_cases hab : a = b <;> simp [Matrix.diagonal, Matrix.one_apply, hab]
  norm_num

/-- The integer word of a sextuple. -/
def wordM (t : Fin 6 → Fin 7) : Matrix (Fin 7) (Fin 7) ℤ :=
  M (t 0) * M (t 1) * M (t 2) * M (t 3) * M (t 4) * M (t 5)

/-- The sum of all entries of the word with the indices `0, 1, 2, 3, 4, 5`. -/
theorem sum_wordM_castSucc : ∑ a, ∑ b, wordM Fin.castSucc a b = -13126451877 := by
  have e : ∀ X : Matrix (Fin 7) (Fin 7) ℤ, ∑ a, ∑ b, X a b = ∑ a, X.mulVec (fun _ => 1) a :=
    fun X => by simp [Matrix.mulVec, dotProduct]
  have h5 : (M 5).mulVec (fun _ => 1) = ![21, 21, 21, 21, 21, 119, 21] := by decide +kernel
  have h4 : (M 4).mulVec ![21, 21, 21, 21, 21, 119, 21] = ![49, 49, 49, 49, 3479, 3479, 49] := by
    decide +kernel
  have h3 : (M 3).mulVec ![49, 49, 49, 49, 3479, 3479, 49] =
      ![-26411, -26411, -26411, 74431, 93639, 93639, -26411] := by decide +kernel
  have h2 : (M 2).mulVec ![-26411, -26411, -26411, 74431, 93639, 93639, -26411] =
      ![-1918399, -1918399, 266511, 1611071, 2283351, 2283351, -1918399] := by decide +kernel
  have h1 : (M 1).mulVec ![-1918399, -1918399, 266511, 1611071, 2283351, 2283351, -1918399] =
      ![-96757899, -87110681, -20286049, 26773551, 50303351, 50303351, -96757899] := by
    decide +kernel
  have h0 : (M 0).mulVec
      ![-96757899, -87110681, -20286049, 26773551, 50303351, 50303351, -96757899] =
      ![-6476459801, -3709355321, -1370493201, 276592799, 1100135799, 1100135799,
        -4047007951] := by decide +kernel
  have hw : wordM Fin.castSucc = M 0 * M 1 * M 2 * M 3 * M 4 * M 5 := rfl
  rw [e, hw]
  simp only [← Matrix.mulVec_mulVec, h5, h4, h3, h2, h1, h0]
  decide +kernel

/-- The sum of all entries is the same for all words with pairwise distinct letters. -/
theorem sum_wordM {t : Fin 6 → Fin 7} (ht : Function.Injective t) :
    ∑ a, ∑ b, wordM t a b = -13126451877 := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 7), ∀ i : Fin 6, σ i.castSucc = t i := by
    have := Equiv.Perm.isMultiplyPretransitive (Fin 7) 6
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin 7)) (Fin.castSuccEmb (n := 6))
      (⟨t, ht⟩ : Fin 6 ↪ Fin 7)
    exact ⟨σ, fun i => DFunLike.congr_fun hσ i⟩
  have h : (wordM t).submatrix σ σ = wordM Fin.castSucc := by
    simp only [wordM, ← hσ, ← Matrix.submatrix_mul_equiv _ _ _ σ, M_perm]
  rw [← sum_wordM_castSucc, ← h, ← Equiv.sum_comp σ]
  exact sum_congr rfl fun a _ => (Equiv.sum_comp σ _).symm

theorem quad_avgDistinct6_B : ∑ a, ∑ b, avgDistinct6 7 7 B a b =
    ((7 * -(15939 / 15625) : ℝ) : ℂ) := by
  have e : ∀ t : Fin 6 → Fin 7, (List.ofFn fun i => B (t i)).prod =
      ((35 : ℝ)⁻¹ ^ 6) • (Int.castRingHom ℂ).mapMatrix (wordM t) := by
    intro t
    rw [prod_six]
    simp only [B, wordM, map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  have h1 : ∀ t : Fin 6 → Fin 7, Function.Injective t →
      ∑ a, ∑ b, (List.ofFn fun i => B (t i)).prod a b =
        ((35 : ℝ)⁻¹ ^ 6) • ((-13126451877 : ℤ) : ℂ) := by
    intro t ht
    simp only [e, Matrix.smul_apply, ← smul_sum, ← sum_wordM ht, Int.cast_sum]
    rfl
  have h2 : ∑ a, ∑ b, avgDistinct6 7 7 B a b = (Nat.descFactorial 7 6 : ℝ)⁻¹ •
      ∑ t : Fin 6 → Fin 7 with Function.Injective t,
        ∑ a, ∑ b, (List.ofFn fun i => B (t i)).prod a b := by
    simp only [avgDistinct6, Matrix.smul_apply, Matrix.sum_apply, ← smul_sum]
    refine congrArg _ (Eq.symm ?_)
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  rw [h2, sum_congr rfl fun t ht => h1 t (mem_filter.mp ht).2, sum_const, card_injective]
  simp only [Nat.descFactorial, nsmul_eq_mul, Complex.real_smul]
  push_cast
  norm_num

/-- The lower bound fails for `n = 7` in every dimension `d ≥ 7`. -/
theorem not_lower_seven {d : ℕ} (hd : 7 ≤ d) : ¬ RechtRe6LowerHolds 7 d := by
  intro H
  have h := lower_mono (by norm_num) hd H B B_posSemidef
  rw [avgAll_B, CStarRing.norm_one, one_pow, one_smul] at h
  have h0 := h.dotProduct_mulVec_nonneg (fun _ => 1)
  have e : star (fun _ : Fin 7 => (1 : ℂ)) ⬝ᵥ (1 + avgDistinct6 7 7 B).mulVec (fun _ => 1) =
      7 + ∑ a, ∑ b, avgDistinct6 7 7 B a b := by
    simp [dotProduct, Matrix.mulVec, sum_add_distrib, Matrix.one_apply]
  rw [e, quad_avgDistinct6_B, show (7 : ℂ) = ((7 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_add,
    Complex.zero_le_real] at h0
  norm_num at h0

end AutoMath.RechtRe6
