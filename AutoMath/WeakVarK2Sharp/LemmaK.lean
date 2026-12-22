module

public import AutoMath.WeakVarK2Sharp.Criterion
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Tactic.LinearCombination

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# A sharp comparison of two sums

For positive semidefinite real matrices `A 1, …, A n` put `P = ∑ i, A i * A i` and
`T = ∑ j, A j * P * A j`. The main result is `lemmaK`: `‖P‖ ^ 2 ≤ (√n + 1) / 2 * ‖T‖`.

Let `η` be a unit eigenvector of `P` for the largest eigenvalue, scaled to `1`, and
`A i η = a η + ξ` with `ξ ⟂ η`. Put `y = a ^ 2` and `z = ‖A i η‖ ^ 2`. The vector `ξ` is orthogonal
to `P η`, and this gives `(1 - z) y ∑ j, ‖A j ξ‖ ^ 2 ≥ (z - y) ^ 2 z` by the Cauchy–Schwarz
inequality. The contribution of `i` to `⟨η, T η⟩` is then at least `2 z ^ (3 / 2) / (1 + √z)`. This
function lies above its tangent at `1 / n`, and the numbers `z` sum to `1`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix Finset

namespace AutoMath.WeakVarK2Sharp

variable {n d : ℕ}

/-! ### Real inequalities -/

theorem scalar_bound {y m q : ℝ} (hy : 0 ≤ y) (hm : 0 ≤ m) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (h : (q ^ 2 - y) ^ 2 * q ^ 2 ≤ m * (1 - q ^ 2) * y) : 2 * q ^ 3 ≤ (y + m) * (1 + q) := by
  rcases hq.eq_or_lt with rfl | hq0
  · nlinarith
  rcases hq1.eq_or_lt with rfl | hq1
  · have h1 : (1 - y) ^ 2 ≤ 0 := by linarith
    have h2 : 1 - y = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))
    linarith
  rcases hy.eq_or_lt with rfl | hy0
  · have h1 : 0 < (q ^ 2 - 0) ^ 2 * q ^ 2 := by
      rw [sub_zero]
      positivity
    linarith
  have h1 : 0 ≤ y * (1 - q) * ((y + m) * (1 + q) - 2 * q ^ 3) := by
    nlinarith [sq_nonneg (y - q ^ 3)]
  have h2 := nonneg_of_mul_nonneg_right h1 (mul_pos hy0 (by linarith))
  linarith

/-- The tangent of `2 q ^ 3 / (1 + q)`, as a function of `q ^ 2`, at `q = s`. -/
theorem tangent_bound {q s x : ℝ} (hq : 0 ≤ q) (hs : 0 ≤ s) (h : 2 * q ^ 3 ≤ x * (1 + q)) :
    s * (3 + 2 * s) * q ^ 2 - s ^ 3 ≤ x * (1 + s) ^ 2 := by
  have h1 : 0 ≤ (1 + q) * (x * (1 + s) ^ 2 - (s * (3 + 2 * s) * q ^ 2 - s ^ 3)) := by
    have h2 := mul_le_mul_of_nonneg_right h (sq_nonneg (1 + s))
    have h3 : 0 ≤ (q - s) ^ 2 * (q * (2 + s) + s) := by positivity
    nlinarith
  have h2 := nonneg_of_mul_nonneg_right h1 (by linarith)
  linarith

/-! ### Vectors -/

theorem dot_self_nonneg (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simpa using dotProduct_star_self_nonneg v

theorem dot_sq_le (u v : Fin d → ℝ) : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ u v

/-- The Cauchy–Schwarz step. `ξ` is orthogonal to `∑ j, A j (A j η)`. -/
theorem cross_bound (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hs : ∀ i, (A i)ᵀ = A i)
    (η ξ : Fin d → ℝ) (h0 : ξ ⬝ᵥ (∑ j, A j * A j) *ᵥ η = 0)
    (h1 : ∑ j, (A j *ᵥ η) ⬝ᵥ (A j *ᵥ η) = 1) (i : Fin n) :
    ((A i *ᵥ ξ) ⬝ᵥ (A i *ᵥ η)) ^ 2 ≤ (A i *ᵥ η) ⬝ᵥ (A i *ᵥ η) *
      (1 - (A i *ᵥ η) ⬝ᵥ (A i *ᵥ η)) * ∑ j, (A j *ᵥ ξ) ⬝ᵥ (A j *ᵥ ξ) := by
  have e0 : ∑ j, (A j *ᵥ ξ) ⬝ᵥ (A j *ᵥ η) = 0 := by
    rw [← h0, sum_mulVec, dotProduct_sum]
    exact sum_congr rfl fun j _ => by rw [← mulVec_mulVec, dot_mulVec_symm (hs j) ξ]
  rw [← add_sum_erase _ _ (mem_univ i)] at e0 h1
  rw [← add_sum_erase _ (fun j => (A j *ᵥ ξ) ⬝ᵥ (A j *ᵥ ξ)) (mem_univ i)]
  have h2 : (∑ j ∈ univ.erase i, (A j *ᵥ ξ) ⬝ᵥ (A j *ᵥ η)) ^ 2 ≤
      (∑ j ∈ univ.erase i, (A j *ᵥ ξ) ⬝ᵥ (A j *ᵥ ξ)) *
        ∑ j ∈ univ.erase i, (A j *ᵥ η) ⬝ᵥ (A j *ᵥ η) :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => dot_self_nonneg _)
      (fun _ _ => dot_self_nonneg _) fun _ _ => dot_sq_le _ _
  have h3 := dot_sq_le (A i *ᵥ ξ) (A i *ᵥ η)
  have h4 : 0 ≤ ∑ j ∈ univ.erase i, (A j *ᵥ η) ⬝ᵥ (A j *ᵥ η) :=
    sum_nonneg fun _ _ => dot_self_nonneg _
  have h5 := dot_self_nonneg (A i *ᵥ η)
  rw [eq_neg_of_add_eq_zero_right e0, neg_sq] at h2
  rw [eq_sub_of_add_eq' h1] at h2 h4
  nlinarith [mul_le_mul_of_nonneg_right h3 h4, mul_le_mul_of_nonneg_left h2 h5]

/-- The lower bound for one index. -/
theorem index_bound (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).PosSemidef)
    {η : Fin d → ℝ} (hη : η ⬝ᵥ η = 1) (hP : (∑ j, A j * A j) *ᵥ η = η) {s : ℝ} (hs0 : 0 ≤ s)
    (i : Fin n) : s * (3 + 2 * s) * ((A i *ᵥ η) ⬝ᵥ (A i *ᵥ η)) - s ^ 3 ≤
      (∑ j, (A j *ᵥ A i *ᵥ η) ⬝ᵥ (A j *ᵥ A i *ᵥ η)) * (1 + s) ^ 2 := by
  have hs : ∀ i, (A i)ᵀ = A i := fun i => by simpa using (hA i).isHermitian.eq
  have quad : ∀ v, v ⬝ᵥ (∑ j, A j * A j) *ᵥ v = ∑ j, (A j *ᵥ v) ⬝ᵥ (A j *ᵥ v) := by
    intro v
    rw [sum_mulVec, dotProduct_sum]
    exact sum_congr rfl fun j _ => by rw [← mulVec_mulVec, dot_mulVec_symm (hs j)]
  have h1 : ∑ j, (A j *ᵥ η) ⬝ᵥ (A j *ᵥ η) = 1 := by rw [← quad, hP, hη]
  obtain ⟨a, ha⟩ : ∃ a, a = η ⬝ᵥ A i *ᵥ η := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = A i *ᵥ η - a • η := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = (A i *ᵥ η) ⬝ᵥ (A i *ᵥ η) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ j, (A j *ᵥ ξ) ⬝ᵥ (A j *ᵥ ξ) := ⟨_, rfl⟩
  have hηξ : η ⬝ᵥ ξ = 0 := by
    rw [hξ, dotProduct_sub, dotProduct_smul, hη, ← ha]
    simp
  have hb : A i *ᵥ η = a • η + ξ := by rw [hξ]; abel
  have hPs : ∀ u v, u ⬝ᵥ (∑ j, A j * A j) *ᵥ v = ((∑ j, A j * A j) *ᵥ u) ⬝ᵥ v := by
    refine dot_mulVec_symm ?_
    simp only [transpose_sum, transpose_mul, hs]
  have hξξ : ξ ⬝ᵥ ξ = z - a ^ 2 := by
    rw [hz, hb]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hη, hηξ,
      dotProduct_comm ξ η, smul_eq_mul]
    ring
  have hsum : ∑ j, (A j *ᵥ A i *ᵥ η) ⬝ᵥ (A j *ᵥ A i *ᵥ η) = a ^ 2 + m := by
    rw [← quad, hb, hm, ← quad]
    simp only [mulVec_add, mulVec_smul, hP, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, hη, hPs η ξ, hηξ, dotProduct_comm ξ η, smul_eq_mul]
    ring
  have hz0 : 0 ≤ z := hz ▸ dot_self_nonneg _
  have hz1 : z ≤ 1 := by
    rw [hz, ← h1]
    exact single_le_sum (f := fun j => (A j *ᵥ η) ⬝ᵥ (A j *ᵥ η))
      (fun _ _ => dot_self_nonneg _) (mem_univ i)
  have hm0 : 0 ≤ m := hm ▸ sum_nonneg fun _ _ => dot_self_nonneg _
  have hr0 : 0 ≤ z - a ^ 2 := hξξ ▸ dot_self_nonneg _
  have key : (z - a ^ 2) ^ 2 * z ≤ m * (1 - z) * a ^ 2 := by
    have ha0 : 0 ≤ a := by simpa [ha] using (hA i).dotProduct_mulVec_nonneg η
    rcases ha0.eq_or_lt with ha0 | ha0
    · have h2 : A i *ᵥ η = 0 := (hA i).dotProduct_mulVec_zero_iff.mp (by simp [← ha, ← ha0])
      have h3 : z = 0 := by rw [hz, h2, dotProduct_zero]
      simp [h3, ← ha0]
    have h2 := cross_bound A hs η ξ (by rw [hP, dotProduct_comm, hηξ]) h1 i
    rw [← hz, ← hm] at h2
    obtain ⟨c, hc⟩ : ∃ c, c = ξ ⬝ᵥ A i *ᵥ ξ := ⟨_, rfl⟩
    have h3 : (A i *ᵥ ξ) ⬝ᵥ (A i *ᵥ η) = a * (z - a ^ 2) + c := by
      have h4 : (A i *ᵥ ξ) ⬝ᵥ η = z - a ^ 2 := by
        rw [← dot_mulVec_symm (hs i), hb, dotProduct_add, dotProduct_smul, dotProduct_comm ξ η,
          hηξ, hξξ, smul_zero, zero_add]
      rw [hb, dotProduct_add, dotProduct_smul, h4, dotProduct_comm (A i *ᵥ ξ) ξ, ← hc, smul_eq_mul]
    have h5 : (z - a ^ 2) ^ 2 ≤ a * c := by
      have h6 := (hA i).dotProduct_mulVec_nonneg (a • ξ - (z - a ^ 2) • η)
      have h7 : ξ ⬝ᵥ A i *ᵥ η = z - a ^ 2 := by
        rw [hb, dotProduct_add, dotProduct_smul, dotProduct_comm ξ η, hηξ, hξξ, smul_zero, zero_add]
      have h8 : η ⬝ᵥ A i *ᵥ ξ = z - a ^ 2 := by
        rw [dot_mulVec_symm (hs i), dotProduct_comm, h7]
      simp only [star_trivial, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, h7, h8, ← hc, ← ha] at h6
      have h9 : 0 ≤ a * (a * c - (z - a ^ 2) ^ 2) := h6.trans_eq (by ring)
      linarith [nonneg_of_mul_nonneg_right h9 ha0]
    rw [h3] at h2
    have h6 : (z - a ^ 2) * z ≤ a * (a * (z - a ^ 2) + c) := by nlinarith
    have h7 : ((z - a ^ 2) * z) ^ 2 ≤ (a * (a * (z - a ^ 2) + c)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hr0 hz0) h6 2
    rcases hz0.eq_or_lt with hz0 | hz0
    · rw [← hz0, mul_zero]
      positivity
    refine le_of_mul_le_mul_left ?_ hz0
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg a)]
  rw [hsum, ← hz]
  have h2 := Real.sq_sqrt hz0
  rw [← h2]
  refine tangent_bound (Real.sqrt_nonneg z) hs0 (scalar_bound (sq_nonneg a) hm0
    (Real.sqrt_nonneg z) (Real.sqrt_le_one.mpr hz1) ?_)
  rw [h2]
  exact key

/-- The bound at a unit vector `η` with `P η = η`. -/
theorem unit_bound (hn : 0 < n) (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).PosSemidef) {η : Fin d → ℝ} (hη : η ⬝ᵥ η = 1)
    (hP : (∑ j, A j * A j) *ᵥ η = η) :
    1 ≤ (√n + 1) / 2 * (η ⬝ᵥ (∑ j, A j * (∑ i, A i * A i) * A j) *ᵥ η) := by
  have hs : ∀ i, (A i)ᵀ = A i := fun i => by simpa using (hA i).isHermitian.eq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨t, ht⟩ : ∃ t, t = √(n : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ Real.sqrt_pos.mpr hn'
  have ht2 : (n : ℝ) = t ^ 2 := by rw [ht, Real.sq_sqrt hn'.le]
  have h1 : ∑ j, (A j *ᵥ η) ⬝ᵥ (A j *ᵥ η) = 1 := by
    have h : η ⬝ᵥ (∑ j, A j * A j) *ᵥ η = 1 := by rw [hP, hη]
    rw [← h, sum_mulVec, dotProduct_sum]
    exact sum_congr rfl fun j _ => by rw [← mulVec_mulVec, dot_mulVec_symm (hs j) η]
  rw [quad_sum A hs, ← ht]
  have h2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) =>
    index_bound A hA hη hP (inv_nonneg.mpr ht0.le) i
  rw [sum_sub_distrib, ← mul_sum, h1, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ht2] at h2
  set S := ∑ i, ∑ j, (A j *ᵥ A i *ᵥ η) ⬝ᵥ (A j *ᵥ A i *ᵥ η)
  have h3 : t⁻¹ * (3 + 2 * t⁻¹) * 1 - t ^ 2 * t⁻¹ ^ 3 = 2 * (t + 1) / t ^ 2 := by
    field_simp
    ring
  have h4 : S * (1 + t⁻¹) ^ 2 = S * (t + 1) ^ 2 / t ^ 2 := by
    field_simp
  rw [h3, h4, div_le_div_iff_of_pos_right (by positivity)] at h2
  nlinarith

/-! ### The largest eigenvalue -/

/-- A positive semidefinite matrix that is not zero has a unit eigenvector for its norm. -/
theorem exists_top (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.PosSemidef) (h0 : P ≠ 0) :
    ∃ η : Fin d → ℝ, η ⬝ᵥ η = 1 ∧ P *ᵥ η = ‖P‖ • η := by
  have hs : Pᵀ = P := by simpa using hP.isHermitian.eq
  have hq : ∀ v, 0 ≤ v ⬝ᵥ P *ᵥ v := fun v => by simpa using hP.dotProduct_mulVec_nonneg v
  have hdot : ∀ x : EuclideanSpace ℝ (Fin d), x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have : Nonempty (Fin d) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact h0 (Subsingleton.elim _ _)
  obtain ⟨x, hx, hmax⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMaxOn
    ⟨EuclideanSpace.single (Classical.arbitrary _) 1, by simp⟩
    (f := fun x => x.ofLp ⬝ᵥ P *ᵥ x.ofLp) (by fun_prop)
  obtain ⟨c, hc⟩ : ∃ c, c = x.ofLp ⬝ᵥ P *ᵥ x.ofLp := ⟨_, rfl⟩
  have hx1 : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    rw [hdot, mem_sphere_zero_iff_norm.mp hx, one_pow]
  have hle : ∀ v, v ⬝ᵥ P *ᵥ v ≤ c * (v ⬝ᵥ v) := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv' : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.mpr (by simpa using hv)
    have h1 := hmax (a := ‖WithLp.toLp 2 v‖⁻¹ • WithLp.toLp 2 v)
      (by simp [norm_smul, hv'.ne'])
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, ← hc] at h1
    have h2 := hdot (WithLp.toLp 2 v)
    simp only at h2
    rw [h2, ← div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h1
    field_simp
  have hc0 : 0 < c := by
    rcases (hc ▸ hq x.ofLp : 0 ≤ c).eq_or_lt with h | h
    · refine absurd ?_ h0
      rw [← norm_le_zero_iff]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      refine norm_le_of_quad hε hs hq fun v => (hle v).trans ?_
      rw [← h, zero_mul]
      exact mul_nonneg hε.le (dot_self_nonneg v)
    · exact h
  have hn : ‖P‖ = c := by
    refine le_antisymm (norm_le_of_quad hc0 hs hq hle) ?_
    have h1 := dot_le_norm_mul P x.ofLp
    rwa [hx1, mul_one, ← hc] at h1
  refine ⟨x.ofLp, hx1, ?_⟩
  have hM : (c • (1 : Matrix (Fin d) (Fin d) ℝ) - P).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul,
        transpose_one, hs]
    · rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul]
      linarith [hle v]
  have h1 := (hM.dotProduct_mulVec_zero_iff (x := x.ofLp)).mp (by
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hx1, ← hc]
    ring)
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h1
  rw [hn, h1]

/-- For positive semidefinite `A 1, …, A n`, `P = ∑ i, A i * A i` and `T = ∑ j, A j * P * A j`:
`‖P‖ ^ 2 ≤ (√n + 1) / 2 * ‖T‖`. -/
theorem lemmaK (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).PosSemidef) :
    ‖∑ i, A i * A i‖ ^ 2 ≤ (√n + 1) / 2 * ‖∑ j, A j * (∑ i, A i * A i) * A j‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : ∀ i, (A i)ᵀ = A i := fun i => by simpa using (hA i).isHermitian.eq
  have hPS : (∑ i, A i * A i).PosSemidef := posSemidef_sum _ fun i _ => by
    simpa [hs i] using posSemidef_conjTranspose_mul_self (A i)
  rcases eq_or_ne (∑ i, A i * A i) 0 with h0 | h0
  · rw [h0, norm_zero, zero_pow two_ne_zero]
    positivity
  obtain ⟨η, hη, hP⟩ := exists_top _ hPS h0
  obtain ⟨c, hc⟩ : ∃ c, c = ‖∑ i, A i * A i‖ := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ norm_pos_iff.mpr h0
  obtain ⟨r, hr⟩ : ∃ r, r = (√c)⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr2 : r * r = c⁻¹ := by rw [hr, ← mul_inv, Real.mul_self_sqrt hc0.le]
  have h1 := unit_bound hn (fun i => r • A i) (fun i => (hA i).smul hr0) hη (by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sum]
    rw [smul_mulVec, hP, smul_smul, hr2, ← hc, inv_mul_cancel₀ hc0.ne', one_smul])
  have h2 : ∑ j, r • A j * (∑ i, r • A i * r • A i) * r • A j =
      (c⁻¹ * c⁻¹) • ∑ j, A j * (∑ i, A i * A i) * A j := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sum]
    congr 1
    rw [← hr2]
    ring
  rw [h2, smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
  have h3 := dot_le_norm_mul (∑ j, A j * (∑ i, A i * A i) * A j) η
  rw [hη, mul_one] at h3
  have h4 : c ^ 2 ≤ (√n + 1) / 2 * (η ⬝ᵥ (∑ j, A j * (∑ i, A i * A i) * A j) *ᵥ η) := by
    have h5 := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
    rw [mul_one] at h5
    refine h5.trans_eq ?_
    field_simp
  rw [← hc]
  exact h4.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- The form used with rational constants: if `‖T‖ ≤ μ ^ 2`, `1 ≤ 2 c ^ 2` and
`n ≤ (2 c ^ 2 - 1) ^ 2`, then `‖P‖ ≤ c μ`. -/
theorem lemmaK_cut (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).PosSemidef) {c μ : ℝ}
    (hc : 0 ≤ c) (hc1 : 1 ≤ 2 * c ^ 2) (hcn : (n : ℝ) ≤ (2 * c ^ 2 - 1) ^ 2) (hμ : 0 ≤ μ)
    (hT : ‖∑ j, A j * (∑ i, A i * A i) * A j‖ ≤ μ ^ 2) : ‖∑ i, A i * A i‖ ≤ c * μ := by
  have h1 : √(n : ℝ) ≤ 2 * c ^ 2 - 1 := (Real.sqrt_le_left (by linarith)).mpr hcn
  refine le_of_sq_le_sq ?_ (mul_nonneg hc hμ)
  calc _ ≤ (√n + 1) / 2 * ‖∑ j, A j * (∑ i, A i * A i) * A j‖ := lemmaK A hA
    _ ≤ c ^ 2 * μ ^ 2 := mul_le_mul (by linarith) hT (norm_nonneg _) (sq_nonneg c)
    _ = (c * μ) ^ 2 := by ring

end AutoMath.WeakVarK2Sharp
