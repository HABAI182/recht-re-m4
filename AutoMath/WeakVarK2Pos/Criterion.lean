module

public import AutoMath.WeakVarK2Pos.Identity
public import AutoMath.WeakVarK2Pos.Reduction

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The criterion for the second Recht–Ré inequality

A certificate that is valid at `n` and a constant for Lemma K give `WeakVarHolds n 2 d`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core (Mat ZPoly)
open AutoMath.WeakVarK2 (WeakVarHolds)
open AutoMath.WeakVarK2Sharp

variable {n d : ℕ}

/-- **The criterion.** A certificate that is valid at `n`, together with a constant `c` allowed in
Lemma K, gives the second Recht–Ré inequality for products of length two and `n` matrices. -/
theorem weakVarHolds_of_valid (hn : 2 ≤ n) {C : Cert} {s c : ℝ} {M : ℕ} (h : Valid C n s M)
    (hq : (0 : ℝ) ≤ C.q) (hQ : 0 < ZPoly.evalR C.Q s) (hsq : ZPoly.evalR C.sq s = (n : ℝ) ^ 2)
    (hQ₀ : ZPoly.evalR C.Q₀ s = ZPoly.evalR C.Q s * (n * (n - 1)))
    (hcut : ZPoly.evalR C.cut s = C.q * (c * n)) (hc : 0 ≤ c) (hc1 : 1 ≤ 2 * c ^ 2)
    (hcn : (n : ℝ) ≤ (2 * c ^ 2 - 1) ^ 2) : WeakVarHolds n 2 d := by
  refine weakVarHolds_of_bound hn fun A hA hT v => ?_
  have hs : ∀ i, (A i)ᵀ = A i := fun i => by simpa using (hA i).isHermitian.eq
  have hP := lemmaK_cut A hA hc hc1 hcn (Nat.cast_nonneg n) (by rwa [← sumAll_eq])
  have hPs : (∑ i, A i * A i)ᵀ = ∑ i, A i * A i := by
    simp only [transpose_sum, transpose_mul, hs]
  have h1 := toC_posSemidef (sub_posSemidef (sumAll_symm A hs) hT)
  have h2 := toC_posSemidef ((sub_posSemidef hPs hP).smul hq)
  have h3 := h.posSemidef (A := fun i => toC (A i)) (fun i => toC_posSemidef (hA i)) (by
    convert h1 using 1
    simp only [hsq, sumAll, map_sub, map_smul, map_one, map_sum, map_mul]) (by
    convert h2 using 1
    simp only [hcut, map_sub, map_smul, map_one, map_sum, map_mul, smul_sub, smul_smul])
  have h4 : (toC (ZPoly.evalR C.Q₀ s • (1 : Matrix (Fin d) (Fin d) ℝ) -
      ZPoly.evalR C.Q s • sumNe A)).PosSemidef := by
    convert h3 using 1
    simp only [sumNe, map_sub, map_smul, map_one, map_sum, map_mul, apply_ite toC, map_zero]
  have h5 := quad_nonneg_of_toC h4 v
  rw [sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, hQ₀, mul_assoc, ← mul_sub] at h5
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h5 hQ)

end AutoMath.WeakVarK2Pos
