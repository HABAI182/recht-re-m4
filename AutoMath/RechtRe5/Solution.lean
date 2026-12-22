module

public import AutoMath.RechtRe4.Solution
public import AutoMath.RechtRe5.Positivity
public import AutoMath.RechtRe5.AlgebraicIdentity
public import AutoMath.RechtRe5.Counterexample

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The exact threshold in the Recht–Ré inequality for products of length five

If `A i ≥ 0`, `∑ i, A i ≤ 1` and `n ≥ 6`, the algebraic identity and the positivity of the Gram
matrices show that `c • 1 - S` and `c • 1 + S` are positive semidefinite, where `S` is the sum over
distinct quintuples and `c = (n - 1) (n - 2) (n - 3) (n - 4) / n ^ 4`. Scaling gives the general
case. For `n = 5` the inequality fails by an explicit example.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace AutoMath.RechtRe5

open RechtRe4 (total_posSemidef norm_le_of_posSemidef)

variable {n d : ℕ}

/-- The inequality on the slice `∑ i, A i ≤ 1`. -/
theorem norm_distinctSum5_le_of_slice (hn : 6 ≤ n) {A : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, (A i).PosSemidef) (h1 : (1 - ∑ i, A i).PosSemidef) :
    ‖distinctSum5 A‖ ≤
      ((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) / (n : ℝ) ^ 4 := by
  have hN : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (4 : ℝ) ≤ n := by linarith
  have hs : (0 : ℝ) ≤ n - 6 := by linarith
  have hU := certU5_nonneg hs
  have hL := certL5_nonneg hs
  rw [sub_add_cancel] at hU hL
  have e1 := total_posSemidef hU hN' hA h1
  have e2 := total_posSemidef hL hN' hA h1
  rw [upper_identity _ rfl hN] at e1
  rw [lower_identity _ rfl hN] at e2
  have h4 : (0 : ℝ) ≤ n - 4 := by linarith
  have h3 : (0 : ℝ) ≤ n - 3 := by linarith
  have h2 : (0 : ℝ) ≤ n - 2 := by linarith
  have h1 : (0 : ℝ) ≤ n - 1 := by linarith
  exact norm_le_of_posSemidef (by positivity) e1 e2

theorem distinctSum5_smul (r : ℝ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    distinctSum5 (fun i => r • A i) = r ^ 5 • distinctSum5 A := by
  simp only [distinctSum5, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sum]
  refine sum_congr rfl fun f _ => ?_
  congr 1
  ring

theorem norm_distinctSum5_le (hn : 6 ≤ n) {A : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, (A i).PosSemidef) :
    ‖distinctSum5 A‖ ≤
      ((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) / (n : ℝ) ^ 4 *
        ‖∑ i, A i‖ ^ 5 := by
  have hP : (∑ i, A i).PosSemidef := Matrix.posSemidef_sum _ fun i _ => hA i
  rcases (norm_nonneg (∑ i, A i)).eq_or_lt with h0 | h0
  · have hz : ∀ i, A i = 0 := fun i =>
      (sum_eq_zero_iff_of_nonneg fun i _ => (hA i).nonneg).mp (norm_eq_zero.mp h0.symm) i
        (mem_univ i)
    simp [distinctSum5, hz]
  · have hi : 0 ≤ ‖∑ i, A i‖⁻¹ := inv_nonneg.mpr h0.le
    have hle : (‖∑ i, A i‖ • (1 : Matrix (Fin d) (Fin d) ℂ) - ∑ i, A i).PosSemidef := by
      rw [← Matrix.nonneg_iff_posSemidef, sub_nonneg, ← Algebra.algebraMap_eq_smul_one]
      exact IsSelfAdjoint.le_algebraMap_norm_self _ hP.isHermitian
    have h := norm_distinctSum5_le_of_slice hn (A := fun i => ‖∑ i, A i‖⁻¹ • A i)
      (fun i => (hA i).smul hi) (by
        have h := hle.smul hi
        rwa [smul_sub, smul_smul, inv_mul_cancel₀ h0.ne', one_smul, smul_sum] at h)
    rwa [distinctSum5_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_comm] at h

/-- The Recht–Ré inequality for products of length five holds for all `n ≥ 6`. -/
theorem holds_of_six_le : ∀ n d : ℕ, 6 ≤ n → 1 ≤ d → RechtRe5Holds n d := by
  intro n d hn _ A hA
  have hN : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have h1 : (0 : ℝ) < n - 1 := by linarith
  have h2 : (0 : ℝ) < n - 2 := by linarith
  have h3 : (0 : ℝ) < n - 3 := by linarith
  have h4 : (0 : ℝ) < n - 4 := by linarith
  have hP : IsSelfAdjoint (∑ i, A i) :=
    (Matrix.posSemidef_sum _ fun i _ => hA i).isHermitian
  have hpow : ‖(∑ i, A i) ^ 5‖ = ‖∑ i, A i‖ ^ 5 :=
    CFC.norm_pow (𝕜 := ℝ) (p := IsSelfAdjoint) _ 5 (by norm_num) hP
  rw [smul_pow, norm_smul, norm_smul, hpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (norm_distinctSum5_le hn hA).trans_eq ?_
  field_simp

/-- The inequality for products of length five holds for all `n ≥ 6` and fails for `n = 5` in every
dimension `d ≥ 2`. -/
theorem target_proof : TargetProp :=
  ⟨holds_of_six_le, not_holds_five⟩

/-- For `n ≥ 5` and `d ≥ 2`, the inequality holds exactly when `n ≥ 6`. -/
theorem exact_threshold : ∀ n d : ℕ, 5 ≤ n → 2 ≤ d → (RechtRe5Holds n d ↔ 6 ≤ n) :=
  holds_iff_of_targetProp target_proof

end AutoMath.RechtRe5
