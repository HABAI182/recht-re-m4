module

public import AutoMath.RechtRe5Upper.Certificate
public import AutoMath.RechtRe5Upper.Statement
public import AutoMath.RechtReL7Core.Identity
public import AutoMath.RechtReL7Core.L7Bridge

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The upper Recht–Ré bound for products of length five of five matrices

If `A i ≥ 0` and `∑ i, A i ≤ 1` for five matrices, the certificate shows that `Q + R * S` is
positive semidefinite, where `S` is the sum of the products over distinct quintuples and
`R / Q = -625 / 24`. Scaling gives the bound for all positive semidefinite quintuples.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace AutoMath.RechtRe5Upper

open RechtReL7Core

variable {d : ℕ}

/-! ### The point `s = 0` -/

theorem evalR_find_atZero (t : IntTree) (x : ℕ) :
    ZPoly.evalR ((atZero t).find x) 0 = ZPoly.evalR (t.find x) 0 := by
  induction t with
  | leaf => rfl
  | node k p l r hl hr =>
    simp only [atZero, IntTree.find]
    cases Nat.beq x k <;> cases Nat.blt x k <;> simp only [Bool.cond_true, Bool.cond_false, hl, hr]
    all_goals cases p <;> simp

theorem evalR_kval_atZero {β : Type*} [DecidableEq β] (t : IntTree) (b u v : List β) :
    ZPoly.evalR (kval (atZero t) b u v) 0 = ZPoly.evalR (kval t b u v) 0 :=
  evalR_find_atZero t _

theorem cast_sub_self : ((5 : ℕ) : ℝ) - (5 : ℕ) = 0 := sub_self _

theorem pos_of_sdd {F : Fam} (h : ∃ T, checkSDD F.feats.length (coefMat 0 F.M) T = true) :
    F.Pos 0 :=
  PosForm.of_point h

theorem pos1_0 : F1_0.Pos 0 := PosForm.of_kernel ker1_0 le_rfl (PosForm.of_point sdd1_0)

theorem good_of_famsCheck {h : ℕ} {Fs : List Fam} (hc : famsCheck h 5 Fs = true)
    (hp : ∀ F ∈ Fs, F.Pos 0) : ∀ F ∈ Fs, F.Good h 5 (((5 : ℕ) : ℝ) - (5 : ℕ)) := by
  intro F hF
  have h1 := List.all_eq_true.mp hc F hF
  simp only [Bool.and_eq_true] at h1
  rw [cast_sub_self]
  exact ⟨h1.1.1, Nat.le_of_ble_eq_true h1.1.2, ZPoly.allNonneg_evalR_nonneg _ _ le_rfl h1.2,
    hp F hF⟩

theorem good0 : ∀ F ∈ fams0, F.Good 0 5 (((5 : ℕ) : ℝ) - (5 : ℕ)) := by
  refine good_of_famsCheck famsCheck0 ?_
  simp only [fams0, List.forall_mem_cons]
  exact ⟨pos_of_sdd sdd0_0, pos_of_sdd sdd0_1, pos_of_sdd sdd0_2, pos_of_sdd sdd0_11, by simp⟩

theorem good1 : ∀ F ∈ fams1, F.Good 1 5 (((5 : ℕ) : ℝ) - (5 : ℕ)) := by
  refine good_of_famsCheck famsCheck1 ?_
  simp only [fams1, List.forall_mem_cons]
  exact ⟨pos1_0, pos_of_sdd sdd1_1, pos_of_sdd sdd1_2, pos_of_sdd sdd1_11, by simp⟩

/-! ### The slice `∑ i, A i ≤ 1` -/

/-- The certificate as an operator inequality. -/
theorem cert_posSemidef {A : Fin 5 → Mat d} (hA : ∀ i, (A i).PosSemidef)
    (h1 : (1 - ∑ i, A i).PosSemidef) :
    ((73728000 : ℝ) • (1 : Mat d) + (-1920000000 : ℝ) • distinctSum 5 A).PosSemidef := by
  have hD : 0 < ZPoly.evalR [1] (((5 : ℕ) : ℝ) - (5 : ℕ)) := by simp
  have e := (frame_bridge_K0 star0 hD good0 A h1).add (frame_bridge_K1 star1 hD good1 hA)
  simp only [cast_sub_self, ← evalR_kval_atZero t0, ← evalR_kval_atZero t1] at e
  rw [word_identity words (by norm_num) (by norm_num) (fun i => (hA i).isHermitian) 0] at e
  simpa using e

/-! ### Scaling -/

theorem avgDistinct5_eq {n : ℕ} (A : Fin n → Mat d) : avgDistinct5 n d A = distinctMean 5 A := by
  rw [avgDistinct5, distinctMean, distinctSum]
  congr 1
  rw [← sum_subtype_eq_sum_filter, subtype_univ]
  exact Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding _ _) _ _ fun _ => rfl

/-- The certificate in terms of the averages: `∑ i, A i ≤ 5` implies `distinctMean 5 A ≤ 1`. -/
theorem slice {A : Fin 5 → Mat d} (hA : ∀ i, (A i).PosSemidef)
    (h1 : ((5 : ℝ) • (1 : Mat d) - ∑ i, A i).PosSemidef) : (1 - distinctMean 5 A).PosSemidef := by
  have h2 := h1.smul (show (0 : ℝ) ≤ 5⁻¹ by norm_num)
  rw [smul_sub, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul, smul_sum] at h2
  have h3 := (cert_posSemidef (fun i => (hA i).smul (show (0 : ℝ) ≤ 5⁻¹ by norm_num)) h2).smul
    (show (0 : ℝ) ≤ 73728000⁻¹ by norm_num)
  have h4 := distinctMean_smul (5 : ℝ)⁻¹ 5 A
  have hf : ((Nat.descFactorial 5 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.descFactorial]
  rw [distinctMean, hf, inv_smul_eq_iff₀ (by norm_num)] at h4
  rw [h4] at h3
  convert h3 using 1
  module

/-- **The upper bound for five matrices.** -/
theorem upper_five (d : ℕ) : RechtRe5UpperHolds 5 d := by
  intro A hA
  rw [avgDistinct5_eq]
  have hP : (∑ i, A i).PosSemidef := Matrix.posSemidef_sum _ fun i _ => hA i
  have h5 : (((5 : ℕ) : ℝ)⁻¹) ≠ 0 := by norm_num
  rcases (norm_nonneg (avgAll 5 d A)).eq_or_lt with h0 | h0
  · have hz : ∀ i, A i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg fun i _ => (hA i).nonneg).mp
        ((smul_eq_zero.mp (norm_eq_zero.mp h0.symm)).resolve_left h5) i (mem_univ i)
    have h2 : distinctMean 5 A = 0 := by simp [distinctMean, distinctSum, hz, List.ofFn_succ]
    rw [← h0, h2, zero_pow (by norm_num), zero_smul, sub_zero]
    exact Matrix.PosSemidef.zero
  · set t : ℝ := ‖avgAll 5 d A‖ with ht
    have hi : 0 ≤ t⁻¹ := inv_nonneg.mpr h0.le
    have hle : (t • (1 : Mat d) - ((5 : ℕ) : ℝ)⁻¹ • ∑ i, A i).PosSemidef := by
      rw [← Matrix.nonneg_iff_posSemidef, sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
      exact IsSelfAdjoint.le_algebraMap_norm_self _ (hP.smul (by positivity)).isHermitian
    have h1 := slice (fun i => (hA i).smul hi) (by
      have h2 := hle.smul (mul_nonneg (Nat.cast_nonneg (α := ℝ) 5) hi)
      rwa [smul_sub, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one,
        mul_right_comm, mul_inv_cancel₀ (by norm_num), one_mul, smul_sum] at h2)
    have h2 := h1.smul (pow_nonneg h0.le 5)
    rwa [distinctMean_smul, smul_sub, smul_smul, ← mul_pow, mul_inv_cancel₀ h0.ne', one_pow,
      one_smul] at h2

/-- The upper bound for products of length five holds for five matrices in every dimension. -/
theorem target_proof : TargetProp :=
  fun d _ => upper_five d

/-- The right-hand side of the bound is the norm of the fifth power of the average. -/
theorem norm_avgAll_pow {n : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, (A i).PosSemidef) : ‖avgAll n d A ^ 5‖ = ‖avgAll n d A‖ ^ 5 :=
  CFC.norm_pow (𝕜 := ℝ) (p := IsSelfAdjoint) _ 5 (by norm_num)
    ((Matrix.posSemidef_sum _ fun i _ => hA i).smul (by positivity)).isHermitian

end AutoMath.RechtRe5Upper
