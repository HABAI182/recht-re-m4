module

public import AutoMath.WeakVarK2.Solution

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# A criterion in terms of quadratic forms

Let `B a` be `n` positive semidefinite matrices indexed by a finite type `ι` with at most `d`
elements. If `∑ b a, ‖B a (B b v)‖² ≤ μ ‖v‖²` for all `v`, and
`∑ b a, ‖B a (B b ψ)‖² - ∑ a, ‖B a (B a ψ)‖² > (1 - 1 / n) μ ‖ψ‖²` for some `ψ`, then the second
Recht–Ré inequality fails for `k = 2` in dimension `d`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix Finset

namespace AutoMath.WeakVarK2Sharp

open AutoMath.WeakVarK2 (WeakVarHolds E_wo E_wr sum_wordProd_two sum_injective_two)

variable {n d : ℕ}

theorem dot_le_norm_mul (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ M *ᵥ v ≤ ‖M‖ * (v ⬝ᵥ v) := by
  have h1 := real_inner_le_norm (WithLp.toLp 2 v) (toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 v))
  have h2 := (toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 v)
  rw [inner_toEuclideanCLM] at h1
  rw [l2_opNorm_toEuclideanCLM] at h2
  have h3 : ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 v‖ = v ⬝ᵥ v := by
    rw [← sq, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  rw [← h3]
  nlinarith [mul_le_mul_of_nonneg_left h2 (norm_nonneg (WithLp.toLp 2 v))]

/-- A symmetric matrix with `0 ≤ M ≤ μ` has norm at most `μ`. -/
theorem norm_le_of_quad {M : Matrix (Fin d) (Fin d) ℝ} {μ : ℝ} (hμ : 0 < μ) (hs : Mᵀ = M)
    (h0 : ∀ v, 0 ≤ v ⬝ᵥ M *ᵥ v) (h1 : ∀ v, v ⬝ᵥ M *ᵥ v ≤ μ * (v ⬝ᵥ v)) : ‖M‖ ≤ μ := by
  rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ hμ.le fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
  set v := x.ofLp
  have e : ∀ u : Fin d → ℝ, ∑ i, u i ^ 2 = u ⬝ᵥ u := fun u => by simp [dotProduct, sq]
  rw [e, e]
  set w := M *ᵥ v with hw
  have hvw : v ⬝ᵥ M *ᵥ w = w ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs]
  have h2 := h0 (μ • v - w)
  simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hvw, ← hw] at h2
  have h3 := h1 v
  have h4 := h1 w
  rw [← hw] at h3
  have h5 : μ * (w ⬝ᵥ w) ≤ μ * (μ ^ 2 * (v ⬝ᵥ v)) := by
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg μ)]
  exact le_of_mul_le_mul_left h5 hμ

theorem dot_mulVec_symm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (u v : ι → ℝ) :
    u ⬝ᵥ M *ᵥ v = (M *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM]

/-- The quadratic form of the sum over all pairs. -/
theorem quad_sum (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i)ᵀ = A i) (v : Fin d → ℝ) :
    v ⬝ᵥ (∑ j, A j * (∑ i, A i * A i) * A j) *ᵥ v =
      ∑ j, ∑ i, (A i *ᵥ A j *ᵥ v) ⬝ᵥ (A i *ᵥ A j *ᵥ v) := by
  rw [sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dot_mulVec_symm (hA j), sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mulVec_mulVec, dot_mulVec_symm (hA i)]

/-- The quadratic form of the sum of the fourth powers. -/
theorem quad_fourth (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i)ᵀ = A i)
    (v : Fin d → ℝ) : v ⬝ᵥ (∑ j, A j * (A j * A j) * A j) *ᵥ v =
      ∑ j, (A j *ᵥ A j *ᵥ v) ⬝ᵥ (A j *ᵥ A j *ᵥ v) := by
  rw [sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, dot_mulVec_symm (hA j), ← mulVec_mulVec,
    dot_mulVec_symm (hA j)]

theorem sum_symm (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i)ᵀ = A i) :
    (∑ j, A j * (∑ i, A i * A i) * A j)ᵀ = ∑ j, A j * (∑ i, A i * A i) * A j := by
  simp only [transpose_sum, transpose_mul, hA, Matrix.mul_assoc]

/-- The criterion for matrices of size `d`. -/
theorem not_holds_of_quad (hn : 2 ≤ n) (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).PosSemidef) {μ : ℝ} (hμ : 0 < μ)
    (h1 : ∀ v, ∑ j, ∑ i, (A i *ᵥ A j *ᵥ v) ⬝ᵥ (A i *ᵥ A j *ᵥ v) ≤ μ * (v ⬝ᵥ v)) (ψ : Fin d → ℝ)
    (h2 : (n - 1) * (μ * (ψ ⬝ᵥ ψ)) <
      n * (∑ j, ∑ i, (A i *ᵥ A j *ᵥ ψ) ⬝ᵥ (A i *ᵥ A j *ᵥ ψ) -
        ∑ j, (A j *ᵥ A j *ᵥ ψ) ⬝ᵥ (A j *ᵥ A j *ᵥ ψ))) : ¬ WeakVarHolds n 2 d := by
  intro H
  have hs : ∀ i, (A i)ᵀ = A i := fun i => by simpa using (hA i).isHermitian.eq
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hnn : 0 ≤ ψ ⬝ᵥ ψ := by simpa using dotProduct_star_self_nonneg ψ
  have h3 : ‖∑ j, A j * (∑ i, A i * A i) * A j‖ ≤ μ := by
    refine norm_le_of_quad hμ (sum_symm A hs) (fun v => ?_) fun v => ?_
    · rw [quad_sum A hs]
      exact sum_nonneg fun j _ => sum_nonneg fun i _ => by
        simpa using dotProduct_star_self_nonneg (A i *ᵥ A j *ᵥ v)
    · rw [quad_sum A hs]
      exact h1 v
  have h4 := dot_le_norm_mul
    (∑ j, A j * (∑ i, A i * A i) * A j - ∑ j, A j * (A j * A j) * A j) ψ
  rw [sub_mulVec, dotProduct_sub, quad_sum A hs, quad_fourth A hs] at h4
  have h5 := H A hA
  rw [E_wo, E_wr, sum_wordProd_two, sum_injective_two, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h5
  have h6 : ((n.descFactorial 2 : ℕ) : ℝ) = n * (n - 1) := by
    have h : n.descFactorial 2 = n * (n - 1) := by simp [Nat.descFactorial, Nat.mul_comm]
    rw [h, Nat.cast_mul, Nat.cast_pred (by omega)]
  rw [h6, inv_mul_le_iff₀ (by nlinarith), ← mul_assoc] at h5
  have h7 : (n : ℝ) * (n - 1) * ((n : ℝ) ^ 2)⁻¹ = (n - 1) / n := by
    field_simp
  rw [h7, div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at h5
  have h8 : (n : ℝ) * ‖∑ j, A j * (∑ i, A i * A i) * A j - ∑ j, A j * (A j * A j) * A j‖ ≤
      (n - 1) * μ := by
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ n - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ n),
    mul_le_mul_of_nonneg_right h8 hnn]

variable {ι : Type*}

/-- The coordinate isometry of an injection. -/
def emb (J : ι ↪ Fin d) : Matrix (Fin d) ι ℝ := Matrix.of fun x k => if x = J k then 1 else 0

theorem emb_iso [DecidableEq ι] (J : ι ↪ Fin d) : (emb J)ᵀ * emb J = 1 := by
  ext i j
  simp only [emb, Matrix.mul_apply, transpose_apply, of_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ite_true, J.injective.eq_iff]
  simp only [eq_comm]

variable [Fintype ι]

theorem emb_dot (J : ι ↪ Fin d) (u v : ι → ℝ) : (emb J *ᵥ u) ⬝ᵥ (emb J *ᵥ v) = u ⬝ᵥ v := by
  classical
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, emb_iso, one_mulVec]

theorem emb_transpose_dot (J : ι ↪ Fin d) (v : Fin d → ℝ) :
    ((emb J)ᵀ *ᵥ v) ⬝ᵥ ((emb J)ᵀ *ᵥ v) ≤ v ⬝ᵥ v := by
  have h1 : 0 ≤ (v - emb J *ᵥ (emb J)ᵀ *ᵥ v) ⬝ᵥ (v - emb J *ᵥ (emb J)ᵀ *ᵥ v) := by
    simpa using dotProduct_star_self_nonneg (v - emb J *ᵥ (emb J)ᵀ *ᵥ v)
  have h2 : v ⬝ᵥ emb J *ᵥ (emb J)ᵀ *ᵥ v = ((emb J)ᵀ *ᵥ v) ⬝ᵥ ((emb J)ᵀ *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, emb_dot, h2,
    dotProduct_comm (emb J *ᵥ _) v, h2] at h1
  linarith

theorem emb_mulVec (J : ι ↪ Fin d) (M : Matrix ι ι ℝ) (v : Fin d → ℝ) :
    (emb J * M * (emb J)ᵀ) *ᵥ v = emb J *ᵥ M *ᵥ (emb J)ᵀ *ᵥ v := by
  simp only [mulVec_mulVec, Matrix.mul_assoc]

theorem emb_cancel (J : ι ↪ Fin d) (v : ι → ℝ) : (emb J)ᵀ *ᵥ emb J *ᵥ v = v := by
  classical
  rw [mulVec_mulVec, emb_iso, one_mulVec]

/-- The criterion for matrices indexed by a type with at most `d` elements. -/
theorem criterion (hn : 2 ≤ n) (B : Fin n → Matrix ι ι ℝ) (hB : ∀ i, (B i).PosSemidef)
    (J : ι ↪ Fin d) {μ : ℝ} (hμ : 0 < μ)
    (h1 : ∀ v, ∑ j, ∑ i, (B i *ᵥ B j *ᵥ v) ⬝ᵥ (B i *ᵥ B j *ᵥ v) ≤ μ * (v ⬝ᵥ v)) (ψ : ι → ℝ)
    (h2 : (n - 1) * (μ * (ψ ⬝ᵥ ψ)) <
      n * (∑ j, ∑ i, (B i *ᵥ B j *ᵥ ψ) ⬝ᵥ (B i *ᵥ B j *ᵥ ψ) -
        ∑ j, (B j *ᵥ B j *ᵥ ψ) ⬝ᵥ (B j *ᵥ B j *ᵥ ψ))) : ¬ WeakVarHolds n 2 d := by
  refine not_holds_of_quad hn (fun i => emb J * B i * (emb J)ᵀ) (fun i => ?_) hμ (fun v => ?_)
    (emb J *ᵥ ψ) ?_
  · simpa using (hB i).mul_mul_conjTranspose_same (emb J)
  · simp only [emb_mulVec, emb_cancel, emb_dot]
    exact (h1 _).trans (mul_le_mul_of_nonneg_left (emb_transpose_dot J v) hμ.le)
  · simpa only [emb_mulVec, emb_cancel, emb_dot] using h2

end AutoMath.WeakVarK2Sharp
