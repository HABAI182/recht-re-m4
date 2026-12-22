module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import AutoMath.RechtRe5.Statement

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The inequality fails for five matrices

Five rank-one matrices with Gaussian integer entries in dimension two have sum `46 • 1`, and the
vector `(1, 1)` shows that the norm of the sum over distinct quintuples exceeds
`120 * 46 ^ 5 / 5 ^ 5`. A coordinate isometry carries the example to every dimension `d ≥ 2`.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.RechtRe5

/-- The five Gaussian-integer vectors. -/
def vec : Fin 5 → Fin 2 → GaussianInt :=
  ![![⟨-3, -2⟩, ⟨-2, 1⟩], ![⟨2, -3⟩, ⟨2, -1⟩], ![⟨1, -1⟩, ⟨3, 3⟩], ![⟨-2, -3⟩, ⟨2, 1⟩],
    ![⟨-1, -2⟩, ⟨-2, 3⟩]]

/-- The rank-one matrices `v * vᴴ` over the Gaussian integers. -/
def gau (i : Fin 5) : Matrix (Fin 2) (Fin 2) GaussianInt := Matrix.vecMulVec (vec i) (star (vec i))

/-- The same matrices over `ℂ`. -/
noncomputable def cex (i : Fin 5) : Matrix (Fin 2) (Fin 2) ℂ :=
  GaussianInt.toComplex.mapMatrix (gau i)

theorem cex_posSemidef (i : Fin 5) : (cex i).PosSemidef := by
  have h : cex i = Matrix.vecMulVec (fun a => GaussianInt.toComplex (vec i a))
      (star fun a => GaussianInt.toComplex (vec i a)) := by
    ext a b
    simp [cex, gau, Matrix.vecMulVec_apply, GaussianInt.toComplex_star]
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

theorem gau_sum : ∑ i, gau i = !![46, 0; 0, 46] := by decide +kernel

theorem gau_perm : (∑ f : Equiv.Perm (Fin 5),
    gau (f 0) * gau (f 1) * gau (f 2) * gau (f 3) * gau (f 4)) =
      !![⟨-7615392, 0⟩, ⟨-311296, -289376⟩; ⟨-311296, 289376⟩, ⟨-7700128, 0⟩] := by
  decide +kernel

theorem cex_sum : ∑ i, cex i = (46 : ℝ) • 1 := by
  simp only [cex, ← map_sum, gau_sum]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [map_ofNat GaussianInt.toComplex 46]

theorem cex_distinctSum : distinctSum5 cex =
    !![-7615392, -311296 - 289376 * Complex.I; -311296 + 289376 * Complex.I, -7700128] := by
  have h : distinctSum5 cex = GaussianInt.toComplex.mapMatrix (∑ f : Equiv.Perm (Fin 5),
      gau (f 0) * gau (f 1) * gau (f 2) * gau (f 3) * gau (f 4)) := by
    simp only [distinctSum5, cex, ← map_mul, ← map_sum]
    congr 1
    refine (Fintype.sum_bijective (fun e : Equiv.Perm (Fin 5) => e.toEmbedding)
      ⟨fun a b hab => Equiv.ext fun x => DFunLike.congr_fun hab x, fun f =>
        ⟨f.equivOfFiniteSelfEmbedding, f.toEmbedding_equivOfFiniteSelfEmbedding⟩⟩
      _ _ fun e => ?_).symm
    simp only [Equiv.coe_toEmbedding]
  rw [h, gau_perm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GaussianInt.toComplex_def₂, Complex.ext_iff]

/-- The five matrices violate the inequality in dimension two. -/
theorem cex_strict : ‖(((5 : ℕ) : ℝ)⁻¹ • ∑ i, cex i) ^ 5‖ <
    ‖(((5 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) - 1) * (((5 : ℕ) : ℝ) - 2) * (((5 : ℕ) : ℝ) - 3) *
      (((5 : ℕ) : ℝ) - 4))⁻¹ • distinctSum5 cex‖ := by
  have hR : ‖(((5 : ℕ) : ℝ)⁻¹ • ∑ i, cex i) ^ 5‖ = (46 / 5) ^ 5 := by
    rw [cex_sum, smul_smul, smul_pow, one_pow, norm_smul, CStarRing.norm_one]; norm_num
  have h := Matrix.l2_opNorm_mulVec (distinctSum5 cex) (WithLp.toLp 2 ![1, 1])
  have h0 : (distinctSum5 cex).mulVec ![1, 1] =
      ![-7926688 - 289376 * Complex.I, -8011424 + 289376 * Complex.I] := by
    ext i
    fin_cases i <;> simp [cex_distinctSum, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h1
  simp only [h0, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
  norm_num at h1
  rw [hR, norm_smul]
  have := norm_nonneg (distinctSum5 cex)
  norm_num
  nlinarith

/-- Coordinate isometry `ℂ² → ℂᵈ`. -/
noncomputable def V {d : ℕ} (hd : 2 ≤ d) : Matrix (Fin d) (Fin 2) ℂ :=
  (1 : Matrix (Fin d) (Fin d) ℂ).submatrix id (Fin.castLE hd)

theorem V_iso {d : ℕ} (hd : 2 ≤ d) : (V hd).conjTranspose * V hd = 1 := by
  ext i j
  have hc : ∀ k : Fin 2, ∀ x : Fin d, V hd x k = if x = Fin.castLE hd k then 1 else 0 :=
    fun k x => Matrix.one_apply
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hc, Matrix.one_apply, apply_ite star,
    star_one, star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Fin.ext_iff, Fin.val_castLE, eq_comm]

theorem mulV {d : ℕ} (hd : 2 ≤ d) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (V hd * X * (V hd).conjTranspose) * (V hd * Y * (V hd).conjTranspose) =
      V hd * (X * Y) * (V hd).conjTranspose := by
  have := V_iso hd
  calc _ = V hd * X * ((V hd).conjTranspose * V hd) * Y * (V hd).conjTranspose := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [this]; simp only [Matrix.mul_assoc, Matrix.mul_one]

theorem normV {d : ℕ} (hd : 2 ≤ d) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖V hd * X * (V hd).conjTranspose‖ = ‖X‖ := by
  have hV : ‖V hd‖ = 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (V hd)
    rw [V_iso, CStarRing.norm_one] at h
    nlinarith [norm_nonneg (V hd)]
  have hV' : ‖(V hd).conjTranspose‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose, hV]
  apply le_antisymm
  · calc _ ≤ ‖V hd * X‖ * ‖(V hd).conjTranspose‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖V hd‖ * ‖X‖ * ‖(V hd).conjTranspose‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ = ‖X‖ := by rw [hV, hV']; ring
  · have e : X = (V hd).conjTranspose * (V hd * X * (V hd).conjTranspose) * V hd := by
      calc X = ((V hd).conjTranspose * V hd) * X * ((V hd).conjTranspose * V hd) := by
            rw [V_iso]; simp
        _ = _ := by simp only [Matrix.mul_assoc]
    calc ‖X‖ = ‖(V hd).conjTranspose * (V hd * X * (V hd).conjTranspose) * V hd‖ :=
          congrArg _ e
      _ ≤ ‖(V hd).conjTranspose * (V hd * X * (V hd).conjTranspose)‖ * ‖V hd‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ ‖(V hd).conjTranspose‖ * ‖V hd * X * (V hd).conjTranspose‖ * ‖V hd‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ = _ := by rw [hV, hV']; ring

/-- The inequality fails for `n = 5` in every dimension `d ≥ 2`. -/
theorem not_holds_five : ∀ d : ℕ, 2 ≤ d → ¬ RechtRe5Holds 5 d := by
  intro d hd H
  have h := H (fun i => V hd * cex i * (V hd).conjTranspose)
    (fun i => (cex_posSemidef i).mul_mul_conjTranspose_same _)
  have e1 : distinctSum5 (fun i => V hd * cex i * (V hd).conjTranspose) =
      V hd * distinctSum5 cex * (V hd).conjTranspose := by
    simp only [distinctSum5, mulV, Matrix.mul_sum, Matrix.sum_mul]
  have e2 : ∑ i, V hd * cex i * (V hd).conjTranspose =
      V hd * (∑ i, cex i) * (V hd).conjTranspose := by
    simp only [Matrix.mul_sum, Matrix.sum_mul]
  have e3 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (V hd * X * (V hd).conjTranspose) ^ 5 =
      V hd * X ^ 5 * (V hd).conjTranspose := by
    intro X; simp only [pow_succ, pow_zero, one_mul, mulV]
  rw [e1, e2, norm_smul, normV, smul_pow, norm_smul, e3, normV, ← norm_smul, ← norm_smul,
    ← smul_pow] at h
  exact absurd h (not_le.mpr cex_strict)

end AutoMath.RechtRe5
