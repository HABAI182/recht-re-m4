module

public import AutoMath.RechtRe7.Statement
public import AutoMath.RechtReL7Core.Norm

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The two one-sided bounds

The average over distinct septuples is Hermitian, so the inequality for products of length seven is
the conjunction of its lower and its upper bound. Each bound follows from its special case
`∑ i, A i ≤ n` by scaling, and each bound passes from dimension `d` to every smaller positive
dimension.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace AutoMath.RechtRe7

open RechtReL7Core (Mat distinctSum distinctMean distinctMean_smul opNorm_le_of_hermitian_bounds)

variable {n m d : ℕ}

/-! ### The average over distinct septuples -/

theorem avgDistinct7_eq (A : Fin n → Mat d) : avgDistinct7 n d A = distinctMean 7 A := by
  rw [avgDistinct7, distinctMean, distinctSum]
  congr 1
  rw [← sum_subtype_eq_sum_filter, subtype_univ]
  exact Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding _ _) _ _ fun _ => rfl

theorem avgDistinct7_isHermitian {A : Fin n → Mat d} (hA : ∀ i, (A i).IsHermitian) :
    (avgDistinct7 n d A).IsHermitian := by
  have h : ∀ i, (A i)ᴴ = A i := hA
  rw [Matrix.IsHermitian, avgDistinct7, Matrix.conjTranspose_smul, star_trivial,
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
    rw [prod_seven, prod_seven]
    simp only [Matrix.conjTranspose_mul, h, Matrix.mul_assoc]
    rfl

/-- The inequality is the conjunction of the two bounds. -/
theorem holds_iff_lower_and_upper :
    RechtRe7Holds n d ↔ RechtRe7LowerHolds n d ∧ RechtRe7UpperHolds n d := by
  constructor
  · intro H
    have key : ∀ A : Fin n → Mat d, (∀ i, (A i).PosSemidef) →
        -algebraMap ℝ (Mat d) (‖avgAll n d A‖ ^ 7) ≤ avgDistinct7 n d A ∧
          avgDistinct7 n d A ≤ algebraMap ℝ (Mat d) (‖avgAll n d A‖ ^ 7) := by
      intro A hA
      have hs : IsSelfAdjoint (avgDistinct7 n d A) :=
        avgDistinct7_isHermitian fun i => (hA i).isHermitian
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
      ((n : ℝ) • (1 : Mat d) - ∑ i, A i).PosSemidef → (1 + σ • distinctMean 7 A).PosSemidef)
    {A : Fin n → Mat d} (hA : ∀ i, (A i).PosSemidef) :
    (‖avgAll n d A‖ ^ 7 • (1 : Mat d) + σ • avgDistinct7 n d A).PosSemidef := by
  rw [avgDistinct7_eq]
  have hP : (∑ i, A i).PosSemidef := Matrix.posSemidef_sum _ fun i _ => hA i
  rcases (norm_nonneg (avgAll n d A)).eq_or_lt with h0 | h0
  · have hz : ∀ i, A i = 0 := fun i => by
      have hn : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Fin.pos i).ne')
      have h1 := (smul_eq_zero.mp (norm_eq_zero.mp h0.symm)).resolve_left hn
      exact (sum_eq_zero_iff_of_nonneg fun i _ => (hA i).nonneg).mp h1 i (mem_univ i)
    have h2 : distinctMean 7 A = 0 := by simp [distinctMean, distinctSum, hz, List.ofFn_succ]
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
    have h2 := h1.smul (pow_nonneg h0.le 7)
    rwa [distinctMean_smul, smul_add, smul_comm σ, smul_smul (t ^ 7), ← mul_pow,
      mul_inv_cancel₀ h0.ne', one_pow, one_smul] at h2

/-! ### Smaller dimensions -/

/-- Coordinate isometry `ℂ ^ m → ℂ ^ d`. -/
def V (h : m ≤ d) : Matrix (Fin d) (Fin m) ℂ :=
  Matrix.of fun x k => if x = Fin.castLE h k then 1 else 0

theorem V_iso (h : m ≤ d) : (V h)ᴴ * V h = 1 := by
  ext i j
  simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true]
  simp only [Fin.ext_iff, Fin.val_castLE, eq_comm]

theorem V_mul (h : m ≤ d) (X Y : Mat m) :
    (V h * X * (V h)ᴴ) * (V h * Y * (V h)ᴴ) = V h * (X * Y) * (V h)ᴴ := by
  calc _ = V h * X * ((V h)ᴴ * V h) * Y * (V h)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [V_iso]; simp only [Matrix.mul_assoc, Matrix.mul_one]

theorem V_cancel (h : m ≤ d) (X : Mat m) : (V h)ᴴ * (V h * X * (V h)ᴴ) * V h = X := by
  calc _ = ((V h)ᴴ * V h) * X * ((V h)ᴴ * V h) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [V_iso, Matrix.one_mul, Matrix.mul_one]

theorem norm_V_conj (hm : 0 < m) (h : m ≤ d) (X : Mat m) : ‖V h * X * (V h)ᴴ‖ = ‖X‖ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hV : ‖V h‖ = 1 := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (V h)
    rw [V_iso, CStarRing.norm_one] at h1
    nlinarith [norm_nonneg (V h)]
  have hV' : ‖(V h)ᴴ‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose, hV]
  have bound : ∀ {a b c e : ℕ} (P : Matrix (Fin a) (Fin b) ℂ) (Y : Matrix (Fin b) (Fin c) ℂ)
      (Q : Matrix (Fin c) (Fin e) ℂ), ‖P‖ = 1 → ‖Q‖ = 1 → ‖P * Y * Q‖ ≤ ‖Y‖ := by
    intro a b c e P Y Q hP hQ
    calc _ ≤ ‖P * Y‖ * ‖Q‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖P‖ * ‖Y‖ * ‖Q‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ = ‖Y‖ := by rw [hP, hQ, one_mul, mul_one]
  refine le_antisymm (bound _ _ _ hV hV') ?_
  have h2 := bound _ (V h * X * (V h)ᴴ) _ hV' hV
  rwa [V_cancel] at h2

theorem avgDistinct7_V_conj (h : m ≤ d) (A : Fin n → Mat m) :
    avgDistinct7 n d (fun i => V h * A i * (V h)ᴴ) = V h * avgDistinct7 n m A * (V h)ᴴ := by
  have e : ∀ t : Fin 7 → Fin n, (List.ofFn fun i => V h * A (t i) * (V h)ᴴ).prod =
      V h * (List.ofFn fun i => A (t i)).prod * (V h)ᴴ := fun t => by
    rw [prod_seven (fun i => V h * A i * (V h)ᴴ) t, prod_seven]
    simp only [V_mul]
  simp only [avgDistinct7, e, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem norm_avgAll_V_conj (hm : 0 < m) (h : m ≤ d) (A : Fin n → Mat m) :
    ‖avgAll n d fun i => V h * A i * (V h)ᴴ‖ = ‖avgAll n m A‖ := by
  rw [← norm_V_conj hm h]
  simp only [avgAll, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem lower_mono (hm : 0 < m) (h : m ≤ d) (H : RechtRe7LowerHolds n d) :
    RechtRe7LowerHolds n m := by
  intro A hA
  have h1 := (H _ fun i => (hA i).mul_mul_conjTranspose_same (V h)).conjTranspose_mul_mul_same
    (V h)
  rwa [norm_avgAll_V_conj hm, avgDistinct7_V_conj, Matrix.mul_add, Matrix.add_mul, V_cancel,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, V_iso] at h1

theorem upper_mono (hm : 0 < m) (h : m ≤ d) (H : RechtRe7UpperHolds n d) :
    RechtRe7UpperHolds n m := by
  intro A hA
  have h1 := (H _ fun i => (hA i).mul_mul_conjTranspose_same (V h)).conjTranspose_mul_mul_same
    (V h)
  rwa [norm_avgAll_V_conj hm, avgDistinct7_V_conj, Matrix.mul_sub, Matrix.sub_mul, V_cancel,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, V_iso] at h1

end AutoMath.RechtRe7
