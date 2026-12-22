module

public import AutoMath.RechtRe4.Blocks

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Word identities for the upper bound

The coefficients of all words of length two to five agree, for symbolic `N`.
-/

@[expose] public section

open Finset

namespace AutoMath.RechtRe4

variable {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}

theorem l4U (A : Fin n → R) (P Q : R) (N : ℝ) (hN : 4 ≤ N)
    (hP : ∑ k, A k = P) (hQ : ∑ k, A k * A k = Q) :
    N⁻¹ • ∑ k, phi4 (certU N) N A (A k) (P - A k) ((P - A k) * (P - A k) - (Q - A k * A k))
      + psi (certU N) N A P Q 1 =
      -∑ f : Fin 4 ↪ Fin n, A (f 0) * A (f 1) * A (f 2) * A (f 3) := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N - 1 ≠ 0 := by linarith
  have h2 : N - 2 ≠ 0 := by linarith
  have h3 : N - 3 ≠ 0 := by linarith
  rw [distinct_sum A P Q hP hQ]
  simp only [phi4, psi, mul_one, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub,
    mul_assoc, sum_add_distrib, sum_sub_distrib, ← smul_sum, ← mul_sum, ← sum_mul, hP, hQ,
    sum_sq_mul hQ, sum_mid_mul, sum_cube_mul, mid_sum hP, mid_sum' hP, mid_sum'' hP, mid_sq hQ]
  rw [alt_comm]
  match_scalars
  all_goals simp only [certU]
  all_goals field_simp
  all_goals ring

theorem l3U (A : Fin n → R) (P Q : R) (N : ℝ) (hN : 4 ≤ N)
    (hP : ∑ k, A k = P) (hQ : ∑ k, A k * A k = Q) :
    N⁻¹ • ∑ k, phi3 (certU N) N A (A k) (P - A k) ((P - A k) * (P - A k) - (Q - A k * A k)) =
      (certU N).g01 • (P * (P * P - Q) + (P * P - Q) * P) := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N - 1 ≠ 0 := by linarith
  have h2 : N - 2 ≠ 0 := by linarith
  have h3 : N - 3 ≠ 0 := by linarith
  simp only [phi3, mul_sub, sub_mul, smul_add, smul_sub,
    mul_assoc, sum_add_distrib, sum_sub_distrib, ← smul_sum, ← mul_sum, ← sum_mul, hP, hQ,
    sum_sq_mul hQ, mid_sum hP]
  match_scalars
  all_goals simp only [certU]
  all_goals field_simp
  all_goals ring

theorem l2U (A : Fin n → R) (P Q : R) (N : ℝ) (hN : 4 ≤ N)
    (hP : ∑ k, A k = P) (hQ : ∑ k, A k * A k = Q) :
    N⁻¹ • ∑ k, (certU N).t01 • (A k * (P - A k) + (P - A k) * A k) =
      -((2 * (certU N).g01) • (P * P - Q)) := by
  have h0 : N ≠ 0 := by linarith
  simp only [mul_sub, sub_mul, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib,
    ← smul_sum, ← mul_sum, ← sum_mul, hP, hQ]
  match_scalars
  all_goals simp only [certU]
  all_goals field_simp
  all_goals ring

set_option maxHeartbeats 4000000 in
-- 52 noncommutative words are compared, each with a rational function of `N` as coefficient.
theorem l5U (A : Fin n → R) (P Q a : R) (N : ℝ) (hN : 4 ≤ N) :
    N⁻¹ • phi5 (certU N) N A a (P - a) ((P - a) * (P - a) - (Q - a * a)) =
      psi (certU N) N A P Q a := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N - 1 ≠ 0 := by linarith
  have h2 : N - 2 ≠ 0 := by linarith
  have h3 : N - 3 ≠ 0 := by linarith
  simp only [phi5, sigma, psi, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub,
    mul_assoc, sum_add_distrib, sum_sub_distrib, ← smul_sum]
  match_scalars
  all_goals simp only [certU]
  all_goals field_simp
  all_goals ring

end AutoMath.RechtRe4
