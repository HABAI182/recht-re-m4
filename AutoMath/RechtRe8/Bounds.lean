module

public import AutoMath.RechtRe8.Statement
public import AutoMath.RechtReL7Core.Norm

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The two one-sided bounds

The average over distinct octuples is Hermitian, so the inequality for products of length eight is
the conjunction of its lower and its upper bound. Each bound follows from its special case
`∑ i, A i ≤ n` by scaling.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace AutoMath.RechtRe8

open RechtReL7Core (Mat distinctSum distinctMean distinctMean_smul opNorm_le_of_hermitian_bounds)

variable {n d : ℕ}

/-! ### The average over distinct octuples -/

theorem avgDistinct8_eq (A : Fin n → Mat d) : avgDistinct8 n d A = distinctMean 8 A := by
  rw [avgDistinct8, distinctMean, distinctSum]
  congr 1
  rw [← sum_subtype_eq_sum_filter, subtype_univ]
  exact Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding _ _) _ _ fun _ => rfl

theorem avgDistinct8_isHermitian {A : Fin n → Mat d} (hA : ∀ i, (A i).IsHermitian) :
    (avgDistinct8 n d A).IsHermitian := by
  have h : ∀ i, (A i)ᴴ = A i := hA
  rw [Matrix.IsHermitian, avgDistinct8, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_sum]
  congr 1
  refine sum_nbij' (fun t => t ∘ Fin.rev) (fun t => t ∘ Fin.rev) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.comp Fin.rev_injective⟩
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.comp Fin.rev_injective⟩
  · intro t _
    funext i
    simp
  · intro t _
    funext i
    simp
  · intro t _
    rw [prod_eight, prod_eight]
    simp only [Matrix.conjTranspose_mul, h, Matrix.mul_assoc]
    rfl

/-- The inequality is the conjunction of the two bounds. -/
theorem holds_iff_lower_and_upper :
    RechtRe8Holds n d ↔ RechtRe8LowerHolds n d ∧ RechtRe8UpperHolds n d := by
  constructor
  · intro H
    have key : ∀ A : Fin n → Mat d, (∀ i, (A i).PosSemidef) →
        -algebraMap ℝ (Mat d) (‖avgAll n d A‖ ^ 8) ≤ avgDistinct8 n d A ∧
          avgDistinct8 n d A ≤ algebraMap ℝ (Mat d) (‖avgAll n d A‖ ^ 8) := by
      intro A hA
      have hs : IsSelfAdjoint (avgDistinct8 n d A) :=
        avgDistinct8_isHermitian fun i => (hA i).isHermitian
      have hm := algebraMap_mono (Mat d) (H A hA)
      exact ⟨(neg_le_neg hm).trans hs.neg_algebraMap_norm_le_self,
        hs.le_algebraMap_norm_self.trans hm⟩
    refine ⟨fun A hA => ?_, fun A hA => ?_⟩
    · have h := (key A hA).1
      rwa [neg_le_iff_add_nonneg', Matrix.nonneg_iff_posSemidef,
        Algebra.algebraMap_eq_smul_one] at h
    · have h := (key A hA).2
      rwa [← sub_nonneg, Matrix.nonneg_iff_posSemidef, Algebra.algebraMap_eq_smul_one] at h
  · rintro ⟨hL, hU⟩ A hA
    exact opNorm_le_of_hermitian_bounds (by positivity) (hU A hA) (hL A hA)

/-! ### Scaling -/

/-- A one-sided bound on the slice `∑ i, A i ≤ n` gives the bound for all positive semidefinite
tuples. The sign `σ` is `1` or `-1`. -/
theorem bound_of_slice {σ : ℝ}
    (h : ∀ A : Fin n → Mat d, (∀ i, (A i).PosSemidef) →
      ((n : ℝ) • (1 : Mat d) - ∑ i, A i).PosSemidef → (1 + σ • distinctMean 8 A).PosSemidef)
    {A : Fin n → Mat d} (hA : ∀ i, (A i).PosSemidef) :
    (‖avgAll n d A‖ ^ 8 • (1 : Mat d) + σ • avgDistinct8 n d A).PosSemidef := by
  rw [avgDistinct8_eq]
  have hP : (∑ i, A i).PosSemidef := Matrix.posSemidef_sum _ fun i _ => hA i
  rcases (norm_nonneg (avgAll n d A)).eq_or_lt with h0 | h0
  · have hz : ∀ i, A i = 0 := fun i => by
      have hn : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Fin.pos i).ne')
      have h1 := (smul_eq_zero.mp (norm_eq_zero.mp h0.symm)).resolve_left hn
      exact (sum_eq_zero_iff_of_nonneg fun i _ => (hA i).nonneg).mp h1 i (mem_univ i)
    have h2 : distinctMean 8 A = 0 := by simp [distinctMean, distinctSum, hz, List.ofFn_succ]
    rw [← h0, h2, zero_pow (by norm_num), zero_smul, smul_zero, add_zero]
    exact Matrix.PosSemidef.zero
  · set t : ℝ := ‖avgAll n d A‖ with ht
    have hi : 0 ≤ t⁻¹ := inv_nonneg.mpr h0.le
    have hn : (n : ℝ) ≠ 0 := by
      intro hn
      rw [avgAll, hn, inv_zero, zero_smul, norm_zero] at ht
      exact h0.ne' ht
    have hle : (t • (1 : Mat d) - (n : ℝ)⁻¹ • ∑ i, A i).PosSemidef := by
      rw [← Matrix.nonneg_iff_posSemidef, sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
      exact IsSelfAdjoint.le_algebraMap_norm_self _
        (hP.smul (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))).isHermitian
    have h1 := h (fun i => t⁻¹ • A i) (fun i => (hA i).smul hi) (by
      have h2 := hle.smul (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hi)
      rwa [smul_sub, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one,
        mul_right_comm, mul_inv_cancel₀ hn, one_mul, smul_sum] at h2)
    have h2 := h1.smul (pow_nonneg h0.le 8)
    rwa [distinctMean_smul, smul_add, smul_comm σ, smul_smul (t ^ 8), ← mul_pow,
      mul_inv_cancel₀ h0.ne', one_pow, one_smul] at h2

end AutoMath.RechtRe8
