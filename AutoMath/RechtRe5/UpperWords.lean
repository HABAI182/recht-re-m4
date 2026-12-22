module

public import AutoMath.RechtRe4.Blocks
public import AutoMath.RechtRe5.Certificate
public import AutoMath.RechtRe5.SumIdentities

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Word identities for the upper bound

For symbolic `N`, the words of length two to four cancel, and the words of length five give
`delta`, the sum over distinct quintuples with a fixed middle letter.
-/

@[expose] public section

open Finset

namespace AutoMath.RechtRe5

open RechtRe4

variable {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}

theorem l4U (A : Fin n → R) (P Q : R) (N : ℝ) (hN : 6 ≤ N)
    (hP : ∑ k, A k = P) (hQ : ∑ k, A k * A k = Q) :
    N⁻¹ • ∑ k, phi4 (certU5 N) N A (A k) (P - A k) ((P - A k) * (P - A k) - (Q - A k * A k))
      + psi (certU5 N) N A P Q 1 = 0 := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N - 1 ≠ 0 := by linarith
  have h2 : N - 2 ≠ 0 := by linarith
  have h3 : N - 3 ≠ 0 := by linarith
  simp only [phi4, psi, mul_one, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub,
    mul_assoc, sum_add_distrib, sum_sub_distrib, ← smul_sum, ← mul_sum, ← sum_mul, hP, hQ,
    sum_sq_mul hQ, sum_mid_mul, sum_cube_mul, mid_sum hP, mid_sum' hP, mid_sum'' hP, mid_sq hQ]
  rw [alt_comm]
  match_scalars
  all_goals simp only [certU5]
  all_goals field_simp
  all_goals ring

theorem l3U (A : Fin n → R) (P Q : R) (N : ℝ) (hN : 6 ≤ N)
    (hP : ∑ k, A k = P) (hQ : ∑ k, A k * A k = Q) :
    N⁻¹ • ∑ k, phi3 (certU5 N) N A (A k) (P - A k) ((P - A k) * (P - A k) - (Q - A k * A k)) =
      (certU5 N).g01 • (P * (P * P - Q) + (P * P - Q) * P) := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N - 1 ≠ 0 := by linarith
  have h2 : N - 2 ≠ 0 := by linarith
  have h3 : N - 3 ≠ 0 := by linarith
  simp only [phi3, mul_sub, sub_mul, smul_add, smul_sub,
    mul_assoc, sum_add_distrib, sum_sub_distrib, ← smul_sum, ← mul_sum, ← sum_mul, hP, hQ,
    sum_sq_mul hQ, mid_sum hP]
  match_scalars
  all_goals simp only [certU5]
  all_goals field_simp
  all_goals ring

theorem l2U (A : Fin n → R) (P Q : R) (N : ℝ) (hN : 6 ≤ N)
    (hP : ∑ k, A k = P) (hQ : ∑ k, A k * A k = Q) :
    N⁻¹ • ∑ k, (certU5 N).t01 • (A k * (P - A k) + (P - A k) * A k) =
      -((2 * (certU5 N).g01) • (P * P - Q)) := by
  have h0 : N ≠ 0 := by linarith
  simp only [mul_sub, sub_mul, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib,
    ← smul_sum, ← mul_sum, ← sum_mul, hP, hQ]
  match_scalars
  all_goals simp only [certU5]
  all_goals field_simp
  all_goals ring

set_option maxHeartbeats 4000000 in
-- 52 noncommutative words are compared, each with a rational function of `N` as coefficient.
theorem l5U (A : Fin n → R) (P Q a : R) (N : ℝ) (hN : 6 ≤ N) :
    N⁻¹ • phi5 (certU5 N) N A a (P - a) ((P - a) * (P - a) - (Q - a * a)) =
      psi (certU5 N) N A P Q a
        - delta A a (P - a) ((P - a) * (P - a) - (Q - a * a)) := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N - 1 ≠ 0 := by linarith
  have h2 : N - 2 ≠ 0 := by linarith
  have h3 : N - 3 ≠ 0 := by linarith
  simp only [phi5, sigma, psi, delta, star2, mul_add, add_mul, mul_sub, sub_mul, smul_add,
    smul_sub, mul_assoc, sum_add_distrib, sum_sub_distrib, ← smul_sum]
  match_scalars
  all_goals simp only [certU5]
  all_goals field_simp
  all_goals ring

end AutoMath.RechtRe5
