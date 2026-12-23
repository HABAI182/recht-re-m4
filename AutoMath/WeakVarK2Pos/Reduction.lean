module

public import AutoMath.WeakVarK2Sharp.LemmaK
public import AutoMath.RechtReL7Core.SDD
public import Mathlib.Analysis.InnerProductSpace.Positive

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# From the operator inequality to the norm inequality

The certificate gives an inequality for complex matrices. Here it is applied to real matrices, and
the norm inequality follows by scaling.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core (Mat)
open AutoMath.WeakVarK2 (WeakVarHolds E_wo E_wr wordProd wordProd_two)
open AutoMath.WeakVarK2Sharp

variable {n d : ℕ}

/-! ### Real and complex matrices -/

/-- A real matrix as a complex matrix. -/
noncomputable def toC : Matrix (Fin d) (Fin d) ℝ →ₐ[ℝ] Mat d := Complex.ofRealAm.mapMatrix

theorem toC_apply (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) : toC M i j = (M i j : ℂ) := rfl

theorem toC_transpose (M : Matrix (Fin d) (Fin d) ℝ) : toC Mᵀ = (toC M)ᴴ := by
  ext i j
  rw [conjTranspose_apply, toC_apply, toC_apply, transpose_apply]
  exact (Complex.conj_ofReal _).symm

theorem toC_posSemidef {M : Matrix (Fin d) (Fin d) ℝ} (h : M.PosSemidef) :
    (toC M).PosSemidef := by
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp h
  rw [map_sum]
  refine posSemidef_sum _ fun k _ => ?_
  convert posSemidef_vecMulVec_self_star fun i => (v k i : ℂ) using 1
  ext i j
  rw [toC_apply, vecMulVec_apply, vecMulVec_apply, Complex.ofReal_mul]
  congr 1
  exact (Complex.conj_ofReal _).symm

theorem quad_nonneg_of_toC {M : Matrix (Fin d) (Fin d) ℝ} (h : (toC M).PosSemidef)
    (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ M *ᵥ v := by
  have h1 := h.dotProduct_mulVec_nonneg fun i => (v i : ℂ)
  have e : star (fun i => (v i : ℂ)) ⬝ᵥ toC M *ᵥ (fun i => (v i : ℂ)) =
      ((v ⬝ᵥ M *ᵥ v : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, Pi.star_apply, toC_apply]
    push_cast
    exact sum_congr rfl fun i _ => by
      congr 1
      exact Complex.conj_ofReal _
  rw [e] at h1
  exact_mod_cast h1

/-- The matrix `r - M` is positive semidefinite if `M` is symmetric with norm at most `r`. -/
theorem sub_posSemidef {M : Matrix (Fin d) (Fin d) ℝ} (hM : Mᵀ = M) {r : ℝ} (h : ‖M‖ ≤ r) :
    (r • (1 : Matrix (Fin d) (Fin d) ℝ) - M).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul,
      transpose_one, hM]
  · rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    exact (dot_le_norm_mul M v).trans (mul_le_mul_of_nonneg_right h (dot_self_nonneg v))

/-! ### The sums -/

/-- The sum of all products `A x * A y * A y * A x`. -/
noncomputable def sumAll (A : Fin n → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ x, ∑ y, A x * A y * A y * A x

/-- The sum of the products `A x * A y * A y * A x` with `x ≠ y`. -/
noncomputable def sumNe (A : Fin n → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ x, ∑ y, if x = y then 0 else A x * A y * A y * A x

theorem sumAll_eq (A : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    sumAll A = ∑ j, A j * (∑ i, A i * A i) * A j := by
  simp only [sumAll, mul_sum, sum_mul, Matrix.mul_assoc]

theorem E_wr_eq (A : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    E_wr n 2 d A = ((n : ℝ) ^ 2)⁻¹ • sumAll A := by
  rw [E_wr, sumAll]
  congr 1
  rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [wordProd_two]
  simp

theorem E_wo_eq (A : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    E_wo n 2 d A = ((n.descFactorial 2 : ℕ) : ℝ)⁻¹ • sumNe A := by
  rw [E_wo, sumNe]
  congr 1
  rw [sum_filter, ← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have e : Function.Injective ((finTwoArrowEquiv (Fin n)).symm (y, x)) ↔ ¬ x = y := by
    constructor
    · rintro h rfl
      exact absurd (@h 0 1 (by simp)) (by simp)
    · intro h i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  rw [wordProd_two]
  by_cases h : x = y
  · rw [ite_eq_right fun h1 => e.mp h1 h, ite_eq_left h]
  · rw [ite_eq_left (e.mpr h), ite_eq_right h]
    simp

section Quad

variable (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hs : ∀ i, (A i)ᵀ = A i)
include hs

theorem quad_term (x y : Fin n) (v : Fin d → ℝ) :
    v ⬝ᵥ (A x * A y * A y * A x) *ᵥ v = (A y *ᵥ A x *ᵥ v) ⬝ᵥ (A y *ᵥ A x *ᵥ v) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    dot_mulVec_symm (hs x), dot_mulVec_symm (hs y)]

theorem sumNe_quad (v : Fin d → ℝ) :
    0 ≤ v ⬝ᵥ sumNe A *ᵥ v ∧ v ⬝ᵥ sumNe A *ᵥ v ≤ v ⬝ᵥ sumAll A *ᵥ v := by
  simp only [sumNe, sumAll, sum_mulVec, dotProduct_sum]
  have h : ∀ x y, 0 ≤ v ⬝ᵥ (if x = y then 0 else A x * A y * A y * A x) *ᵥ v ∧
      v ⬝ᵥ (if x = y then 0 else A x * A y * A y * A x) *ᵥ v ≤
        v ⬝ᵥ (A x * A y * A y * A x) *ᵥ v := by
    intro x y
    have h1 := (quad_term A hs x y v).symm ▸ dot_self_nonneg (A y *ᵥ A x *ᵥ v)
    split_ifs
    · rw [zero_mulVec, dotProduct_zero]
      exact ⟨le_rfl, h1⟩
    · exact ⟨h1, le_rfl⟩
  exact ⟨sum_nonneg fun x _ => sum_nonneg fun y _ => (h x y).1,
    sum_le_sum fun x _ => sum_le_sum fun y _ => (h x y).2⟩

theorem sumNe_symm : (sumNe A)ᵀ = sumNe A := by
  simp only [sumNe, transpose_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs
  · exact transpose_zero
  · simp only [transpose_mul, hs, Matrix.mul_assoc]

theorem sumAll_symm : (sumAll A)ᵀ = sumAll A := by
  rw [sumAll_eq, sum_symm A hs]

end Quad

/-! ### The norm inequality -/

/-- The bound for tuples with `‖∑ x y, A x * A y * A y * A x‖ ≤ n ^ 2` gives the inequality. -/
theorem weakVarHolds_of_bound (hn : 2 ≤ n)
    (H : ∀ A : Fin n → Matrix (Fin d) (Fin d) ℝ, (∀ i, (A i).PosSemidef) →
      ‖sumAll A‖ ≤ (n : ℝ) ^ 2 → ∀ v, v ⬝ᵥ sumNe A *ᵥ v ≤ n * (n - 1) * (v ⬝ᵥ v)) :
    WeakVarHolds n 2 d := by
  intro A hA
  have hs : ∀ i, (A i)ᵀ = A i := fun i => by simpa using (hA i).isHermitian.eq
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n * (n - 1) := mul_pos hn0 (by linarith)
  have hD : ((n.descFactorial 2 : ℕ) : ℝ) = n * (n - 1) := by
    rw [Nat.cast_descFactorial_two]
  rw [E_wo_eq, E_wr_eq, norm_smul, norm_smul, hD, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hn1]
  obtain ⟨t, ht⟩ : ∃ t, t = ‖sumAll A‖ := ⟨_, rfl⟩
  rw [← ht]
  -- It suffices to consider bounds `r > ‖sumAll A‖`.
  have key : ∀ r, t < r → ‖sumNe A‖ ≤ n * (n - 1) * (((n : ℝ) ^ 2)⁻¹ * r) := by
    intro r hr
    have hr0 : 0 < r := (ht ▸ norm_nonneg (sumAll A)).trans_lt hr
    obtain ⟨c, hc⟩ : ∃ c, c = √(√((n : ℝ) ^ 2 / r)) := ⟨_, rfl⟩
    have hc0 : 0 ≤ c := hc ▸ Real.sqrt_nonneg _
    have hc4 : c * c * (c * c) = (n : ℝ) ^ 2 / r := by
      rw [hc, Real.mul_self_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt (by positivity)]
    have hmul : ∀ x y, c • A x * c • A y * c • A y * c • A x =
        (c * c * (c * c)) • (A x * A y * A y * A x) := fun x y => by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      ring
    have h1 := H (fun i => c • A i) (fun i => (hA i).smul hc0) (by
      simp only [sumAll, hmul, ← smul_sum]
      rw [norm_smul, hc4, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_le_iff₀ hr0]
      exact mul_le_mul_of_nonneg_left (ht ▸ hr.le) (by positivity))
    refine norm_le_of_quad (by positivity) (sumNe_symm A hs)
      (fun v => (sumNe_quad A hs v).1) fun v => ?_
    have h2 := h1 v
    have e : sumNe (fun i => c • A i) = (c * c * (c * c)) • sumNe A := by
      simp only [sumNe, hmul, smul_sum, smul_ite, smul_zero]
    rw [e, smul_mulVec, dotProduct_smul, smul_eq_mul, hc4, div_mul_eq_mul_div,
      div_le_iff₀ hr0] at h2
    have h3 : v ⬝ᵥ sumNe A *ᵥ v = ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) ^ 2 * (v ⬝ᵥ sumNe A *ᵥ v)) := by
      rw [inv_mul_cancel_left₀ (by positivity)]
    rw [h3]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    ring
  refine le_of_forall_gt_imp_ge_of_dense fun x hx => ?_
  have hp : 0 < n * (n - 1) * ((n : ℝ) ^ 2)⁻¹ := by positivity
  have h1 := key (x / (n * (n - 1) * ((n : ℝ) ^ 2)⁻¹)) (by
    rw [lt_div_iff₀ hp]
    linarith)
  refine h1.trans_eq ?_
  rw [← mul_assoc]
  exact mul_div_cancel₀ _ hp.ne'

end AutoMath.WeakVarK2Pos
