module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import AutoMath.RechtReL7Core.SDD

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# From two operator inequalities to the norm inequality

`distinctSum m A` is the sum of the products `A (f 0) * ⋯ * A (f (m - 1))` over all injective maps
`f : Fin m → Fin n`. If its normalized form lies between `-1` and `1` whenever `∑ i, A i ≤ n`, then
its norm is at most the `m`-th power of the norm of the average, for all positive semidefinite
tuples.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace AutoMath.RechtReL7Core

variable {n d : ℕ}

/-- The sum of the products of `m` matrices with pairwise distinct indices. -/
noncomputable def distinctSum (m : ℕ) (A : Fin n → Mat d) : Mat d :=
  ∑ f : Fin m ↪ Fin n, (List.ofFn fun i => A (f i)).prod

/-- The average of the products of `m` matrices with pairwise distinct indices. -/
noncomputable def distinctMean (m : ℕ) (A : Fin n → Mat d) : Mat d :=
  (n.descFactorial m : ℝ)⁻¹ • distinctSum m A

/-- A matrix between `-r` and `r` has norm at most `r`. -/
theorem opNorm_le_of_hermitian_bounds {M : Mat d} {r : ℝ} (hr : 0 ≤ r)
    (h1 : (r • (1 : Mat d) - M).PosSemidef) (h2 : (r • (1 : Mat d) + M).PosSemidef) : ‖M‖ ≤ r := by
  have hs : IsSelfAdjoint M := by
    have h := (IsSelfAdjoint.all r).smul (IsSelfAdjoint.one (Mat d)) |>.sub
      (show IsSelfAdjoint _ from h1.isHermitian)
    rwa [sub_sub_cancel] at h
  rw [← Matrix.nonneg_iff_posSemidef, ← Algebra.algebraMap_eq_smul_one] at h1 h2
  rcases subsingleton_or_nontrivial (Mat d) with hd | hd
  · rw [Subsingleton.elim M 0, norm_zero]
    exact hr
  have h1' : M ≤ algebraMap ℝ _ r := sub_nonneg.mp h1
  have h2' : algebraMap ℝ _ (-r) ≤ M := by
    rw [map_neg]
    exact neg_le_iff_add_nonneg'.mpr h2
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum M hs with h | h
  · exact (le_algebraMap_iff_spectrum_le hs).mp h1' _ h
  · linarith [(algebraMap_le_iff_le_spectrum hs).mp h2' _ h]

theorem prod_ofFn_smul (r : ℝ) : ∀ (m : ℕ) (B : Fin m → Mat d),
    (List.ofFn fun i => r • B i).prod = r ^ m • (List.ofFn B).prod
  | 0, _ => by simp
  | m + 1, B => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      prod_ofFn_smul r m fun i => B i.succ, smul_mul_smul_comm, pow_succ']

theorem distinctMean_smul (r : ℝ) (m : ℕ) (A : Fin n → Mat d) :
    distinctMean m (fun i => r • A i) = r ^ m • distinctMean m A := by
  simp only [distinctMean, distinctSum, prod_ofFn_smul]
  rw [← smul_sum, smul_comm]

/-- **Homogenization.** The two bounds on the slice `∑ i, A i ≤ n` imply the norm inequality for
all positive semidefinite tuples. -/
theorem norm_distinctMean_le (m : ℕ)
    (h : ∀ A : Fin n → Mat d, (∀ i, (A i).PosSemidef) →
      ((n : ℝ) • (1 : Mat d) - ∑ i, A i).PosSemidef →
        (1 + distinctMean m A).PosSemidef ∧ (1 - distinctMean m A).PosSemidef)
    {A : Fin n → Mat d} (hA : ∀ i, (A i).PosSemidef) :
    ‖(n.descFactorial m : ℝ)⁻¹ • distinctSum m A‖ ≤ ‖(n : ℝ)⁻¹ • ∑ i, A i‖ ^ m := by
  change ‖distinctMean m A‖ ≤ _
  have key : ∀ B : Fin n → Mat d, (∀ i, (B i).PosSemidef) →
      ((n : ℝ) • (1 : Mat d) - ∑ i, B i).PosSemidef → ‖distinctMean m B‖ ≤ 1 := by
    intro B hB hB'
    obtain ⟨h1, h2⟩ := h B hB hB'
    rw [← one_smul ℝ (1 : Mat d)] at h1 h2
    exact opNorm_le_of_hermitian_bounds zero_le_one h2 h1
  have hP : (∑ i, A i).PosSemidef := Matrix.posSemidef_sum _ fun i _ => hA i
  rcases (norm_nonneg ((n : ℝ)⁻¹ • ∑ i, A i)).eq_or_lt with h0 | h0
  · have hz : ∀ i, A i = 0 := fun i => by
      have hn : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Fin.pos i).ne')
      have h1 := (smul_eq_zero.mp (norm_eq_zero.mp h0.symm)).resolve_left hn
      exact (sum_eq_zero_iff_of_nonneg fun i _ => (hA i).nonneg).mp h1 i (mem_univ i)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_zero]
      exact key A hA (by simpa [hz] using Matrix.PosSemidef.one.smul (Nat.cast_nonneg (α := ℝ) n))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      rw [← h0, zero_pow (Nat.succ_ne_zero m)]
      simp [distinctMean, distinctSum, hz, List.ofFn_succ]
  · set t : ℝ := ‖(n : ℝ)⁻¹ • ∑ i, A i‖ with ht
    have hi : 0 ≤ t⁻¹ := inv_nonneg.mpr h0.le
    have hn : (n : ℝ) ≠ 0 := by
      rintro hn
      rw [hn, inv_zero, zero_smul, norm_zero] at ht
      exact h0.ne' ht
    have hle : (t • (1 : Mat d) - (n : ℝ)⁻¹ • ∑ i, A i).PosSemidef := by
      rw [← Matrix.nonneg_iff_posSemidef, sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
      exact IsSelfAdjoint.le_algebraMap_norm_self _
        (hP.smul (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))).isHermitian
    have h1 := key (fun i => t⁻¹ • A i) (fun i => (hA i).smul hi) (by
      have h2 := hle.smul (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hi)
      rwa [smul_sub, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one,
        mul_right_comm, mul_inv_cancel₀ hn, one_mul, smul_sum] at h2)
    rwa [distinctMean_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one] at h1

end AutoMath.RechtReL7Core
