module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Order
public import AutoMath.RechtRe4.Statement
public import AutoMath.RechtRe4.Positivity
public import AutoMath.RechtRe4.AlgebraicIdentity

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Proof of the Recht–Ré inequality for products of length four

If `A i ≥ 0` and `∑ i, A i ≤ 1`, the algebraic identity and the positivity of the Gram matrices show
that `c • 1 - S` and `c • 1 + S` are positive semidefinite, where `S` is the sum over distinct
quadruples and `c = (n - 1) (n - 2) (n - 3) / n ^ 3`. Scaling gives the general case.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace AutoMath.RechtRe4

variable {n d : ℕ}

theorem quad_posSemidef {m : ℕ} {G : Fin m → Fin m → ℝ} (hG : IsGram G)
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) (u v : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (huv : ∀ i, u i = (v i).conjTranspose) : (quad G u v M).PosSemidef := by
  obtain ⟨r, w, N, hw, h⟩ := hG
  exact posSemidef_of_factor G w N hw h M hM u v huv

theorem conj_posSemidef {M g : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef)
    (hg : g.conjTranspose = g) : (g * M * g).PosSemidef := by
  have h := hM.conjTranspose_mul_mul_same g
  rwa [hg] at h

theorem blockA_posSemidef {c : Cert} (hc : c.Nonneg) {N : ℝ} (hN : 4 ≤ N)
    {A : Fin n → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).PosSemidef) (k : Fin n)
    {p T : Matrix (Fin d) (Fin d) ℂ} (hp : p.conjTranspose = p) (hT : T.conjTranspose = T) :
    (blockA c N A k p T).PosSemidef := by
  have hs : ∀ i, (A i).conjTranspose = A i := fun i => (hA i).isHermitian
  have h2 : 0 ≤ (N - 2)⁻¹ := inv_nonneg.mpr (by linarith)
  refine ((quad_posSemidef hc.T (hA k) _ _ fun i => ?_).add
    ((Matrix.posSemidef_sum _ fun x _ => quad_posSemidef hc.S (hA k) _ _ fun i => ?_).smul h2)).add
    ((Matrix.posSemidef_sum _ fun x _ => Matrix.posSemidef_sum _ fun y _ =>
      conj_posSemidef (hA k) ?_).smul hc.r1)
  · fin_cases i <;> simp [hs, hp, hT]
  · fin_cases i <;> simp [hs, hp, hT]
  · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, star_trivial, hs, hp, hT]
    simp only [add_comm]

theorem blockM_posSemidef {c : Cert} (hc : c.Nonneg) {N : ℝ} (hN : 4 ≤ N)
    {A : Fin n → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).PosSemidef)
    {P T M : Matrix (Fin d) (Fin d) ℂ} (hP : P.conjTranspose = P) (hT : T.conjTranspose = T)
    (hM : M.PosSemidef) : (blockM c N A P T M).PosSemidef := by
  have hs : ∀ i, (A i).conjTranspose = A i := fun i => (hA i).isHermitian
  have h1 : 0 ≤ (N - 1)⁻¹ := inv_nonneg.mpr (by linarith)
  refine ((quad_posSemidef hc.G hM _ _ fun i => ?_).add
    ((Matrix.posSemidef_sum _ fun x _ => quad_posSemidef hc.H hM _ _ fun i => ?_).smul h1)).add
    ((Matrix.posSemidef_sum _ fun x _ => Matrix.posSemidef_sum _ fun y _ =>
      conj_posSemidef hM ?_).smul hc.r0)
  · fin_cases i <;> simp [hT]
  · fin_cases i <;> simp [hs, hP, hT]
  · simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, star_trivial, hs, hP, hT]
    simp only [add_comm]

theorem total_posSemidef {c : Cert} (hc : c.Nonneg) {N : ℝ} (hN : 4 ≤ N)
    {A : Fin n → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).PosSemidef)
    (h1 : (1 - ∑ i, A i).PosSemidef) :
    (total c N A (∑ k, A k) (∑ k, A k * A k)).PosSemidef := by
  have hs : ∀ i, (A i).conjTranspose = A i := fun i => (hA i).isHermitian
  have hP : (∑ k, A k).conjTranspose = ∑ k, A k := by simp only [Matrix.conjTranspose_sum, hs]
  have hN' : 0 ≤ N⁻¹ := inv_nonneg.mpr (by linarith)
  refine (blockM_posSemidef hc hN hA hP ?_ h1).add
    ((Matrix.posSemidef_sum _ fun k _ => blockA_posSemidef hc hN hA k ?_ ?_).smul hN')
  all_goals simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_sum, hs]

theorem norm_le_of_posSemidef {M : Matrix (Fin d) (Fin d) ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h1 : (r • (1 : Matrix (Fin d) (Fin d) ℂ) - M).PosSemidef)
    (h2 : (r • (1 : Matrix (Fin d) (Fin d) ℂ) + M).PosSemidef) : ‖M‖ ≤ r := by
  have hs : IsSelfAdjoint M := by
    have h := (IsSelfAdjoint.all r).smul (IsSelfAdjoint.one (Matrix (Fin d) (Fin d) ℂ)) |>.sub
      (show IsSelfAdjoint _ from h1.isHermitian)
    rwa [sub_sub_cancel] at h
  rw [← Matrix.nonneg_iff_posSemidef, ← Algebra.algebraMap_eq_smul_one] at h1 h2
  rcases subsingleton_or_nontrivial (Matrix (Fin d) (Fin d) ℂ) with hd | hd
  · rw [Subsingleton.elim M 0, norm_zero]
    exact hr
  have h1' : M ≤ algebraMap ℝ _ r := sub_nonneg.mp h1
  have h2' : algebraMap ℝ _ (-r) ≤ M := by
    rw [map_neg]
    exact neg_le_iff_add_nonneg'.mpr h2
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum M hs with h | h
  · exact (le_algebraMap_iff_spectrum_le hs).mp h1' _ h
  · linarith [(algebraMap_le_iff_le_spectrum hs).mp h2' _ h]

/-- The inequality on the slice `∑ i, A i ≤ 1`. -/
theorem norm_distinctSum_le_of_slice (hn : 4 ≤ n) {A : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, (A i).PosSemidef) (h1 : (1 - ∑ i, A i).PosSemidef) :
    ‖distinctSum A‖ ≤ ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) / (n : ℝ) ^ 3 := by
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : (0 : ℝ) ≤ n - 4 := by linarith
  have hU := certU_nonneg hs
  have hL := certL_nonneg hs
  rw [sub_add_cancel] at hU hL
  have e1 := total_posSemidef hU hN hA h1
  have e2 := total_posSemidef hL hN hA h1
  rw [upper_identity _ rfl hN] at e1
  rw [lower_identity _ rfl hN] at e2
  have h3 : (0 : ℝ) ≤ n - 3 := by linarith
  have h2 : (0 : ℝ) ≤ n - 2 := by linarith
  have h1 : (0 : ℝ) ≤ n - 1 := by linarith
  exact norm_le_of_posSemidef (by positivity) e1 e2

theorem distinctSum_smul (r : ℝ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    distinctSum (fun i => r • A i) = r ^ 4 • distinctSum A := by
  simp only [distinctSum, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sum]
  refine sum_congr rfl fun f _ => ?_
  congr 1
  ring

theorem norm_distinctSum_le (hn : 4 ≤ n) {A : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, (A i).PosSemidef) :
    ‖distinctSum A‖ ≤ ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) / (n : ℝ) ^ 3 *
      ‖∑ i, A i‖ ^ 4 := by
  have hP : (∑ i, A i).PosSemidef := Matrix.posSemidef_sum _ fun i _ => hA i
  rcases (norm_nonneg (∑ i, A i)).eq_or_lt with h0 | h0
  · have hz : ∀ i, A i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg fun i _ => (hA i).nonneg).mp (norm_eq_zero.mp h0.symm) i
        (mem_univ i)
    simp [distinctSum, hz]
  · have hi : 0 ≤ ‖∑ i, A i‖⁻¹ := inv_nonneg.mpr h0.le
    have hle : (‖∑ i, A i‖ • (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ i, A i).PosSemidef := by
      rw [← Matrix.nonneg_iff_posSemidef, sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
      exact IsSelfAdjoint.le_algebraMap_norm_self _ hP.isHermitian
    have h := norm_distinctSum_le_of_slice hn (A := fun i => ‖∑ i, A i‖⁻¹ • A i)
      (fun i => (hA i).smul hi) (by
        have h := hle.smul hi
        rwa [smul_sub, smul_smul, inv_mul_cancel₀ h0.ne', one_smul, smul_sum] at h)
    rwa [distinctSum_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_comm] at h

/-- The Recht–Ré inequality for products of length four. -/
theorem target_proof : TargetProp := by
  intro n d hn _ A hA
  have hN : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have h1 : (0 : ℝ) < n - 1 := by linarith
  have h2 : (0 : ℝ) < n - 2 := by linarith
  have h3 : (0 : ℝ) < n - 3 := by linarith
  have hP : IsSelfAdjoint (∑ i, A i) :=
    (Matrix.posSemidef_sum _ fun i _ => hA i).isHermitian
  have hpow : ‖(∑ i, A i) ^ 4‖ = ‖∑ i, A i‖ ^ 4 := hP.norm_pow_two_pow 2
  rw [smul_pow, norm_smul, norm_smul, hpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (norm_distinctSum_le hn hA).trans_eq ?_
  field_simp

end AutoMath.RechtRe4
