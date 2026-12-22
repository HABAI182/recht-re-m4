module

public import AutoMath.RechtRe4.AlgebraicIdentity
public import AutoMath.RechtRe5.UpperWords
public import AutoMath.RechtRe5.LowerWords

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The algebraic identity for products of length five

`c • 1 ∓ ∑ A i₁ * A i₂ * A i₃ * A i₄ * A i₅`, summed over distinct indices, is the sum of the blocks
of the certificate, in every real algebra and for every `n ≥ 6`.
-/

@[expose] public section

open Finset

namespace AutoMath.RechtRe5

open RechtRe4

variable {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}

theorem total_eq5 (c : Cert) (N : ℝ) (hn : (n : ℝ) = N) (hN : 4 ≤ N) (A : Fin n → R) (P Q : R)
    (E : Fin n → R) (hP : ∑ k, A k = P) (hQ : ∑ k, A k * A k = Q) (h1 : N⁻¹ * c.t00 = c.g00)
    (h2 : N⁻¹ • ∑ k, c.t01 • (A k * (P - A k) + (P - A k) * A k) =
      -((2 * c.g01) • (P * P - Q)))
    (h3 : N⁻¹ • ∑ k, phi3 c N A (A k) (P - A k) ((P - A k) * (P - A k) - (Q - A k * A k)) =
      c.g01 • (P * (P * P - Q) + (P * P - Q) * P))
    (h4 : N⁻¹ • ∑ k, phi4 c N A (A k) (P - A k) ((P - A k) * (P - A k) - (Q - A k * A k))
      + psi c N A P Q 1 = 0)
    (h5 : ∀ k, N⁻¹ • phi5 c N A (A k) (P - A k) ((P - A k) * (P - A k) - (Q - A k * A k)) =
      psi c N A P Q (A k) + E k) :
    total c N A P Q = c.g00 • (1 : R) + ∑ k, E k := by
  have e1 : N⁻¹ • c.t00 • P = c.g00 • P := by rw [smul_smul, h1]
  have h5' : N⁻¹ • ∑ k, phi5 c N A (A k) (P - A k)
      ((P - A k) * (P - A k) - (Q - A k * A k)) = ∑ k, psi c N A P Q (A k) + ∑ k, E k := by
    rw [smul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => h5 k
  rw [total, blockM_eq c N hn hN A P Q hP hQ, psi_slack c N A P Q hP,
    sum_congr rfl fun k _ => blockA_eq c N hn hN A P Q hP hQ k _ _ rfl rfl]
  simp only [sum_add_distrib (s := univ), smul_add N⁻¹]
  rw [← smul_sum (r := c.t00), hP, e1, h2, h3, h5', eq_neg_of_add_eq_zero_left h4, sub_mul 1 P,
    mul_sub _ 1 P, one_mul, mul_one]
  module

theorem upper_identity (N : ℝ) (hn : (n : ℝ) = N) (hN : 6 ≤ N) (A : Fin n → R) :
    total (certU5 N) N A (∑ k, A k) (∑ k, A k * A k) =
      ((N - 4) * (N - 3) * (N - 2) * (N - 1) / N ^ 4) • (1 : R)
        - ∑ f : Fin 5 ↪ Fin n, A (f 0) * A (f 1) * A (f 2) * A (f 3) * A (f 4) := by
  have h0 : N ≠ 0 := by linarith
  rw [sub_eq_add_neg, sum_middle, ← sum_neg_distrib]
  refine total_eq5 (certU5 N) N hn (by linarith) A _ _ _ rfl rfl ?_ (l2U A _ _ N hN rfl rfl)
    (l3U A _ _ N hN rfl rfl) (l4U A _ _ N hN rfl rfl) fun k => ?_
  · simp only [certU5]
    field_simp
  · rw [middle_eq A _ _ rfl rfl k, ← sub_eq_add_neg]
    exact l5U A _ _ (A k) N hN

theorem lower_identity (N : ℝ) (hn : (n : ℝ) = N) (hN : 6 ≤ N) (A : Fin n → R) :
    total (certL5 N) N A (∑ k, A k) (∑ k, A k * A k) =
      ((N - 4) * (N - 3) * (N - 2) * (N - 1) / N ^ 4) • (1 : R)
        + ∑ f : Fin 5 ↪ Fin n, A (f 0) * A (f 1) * A (f 2) * A (f 3) * A (f 4) := by
  have h0 : N ≠ 0 := by linarith
  rw [sum_middle]
  refine total_eq5 (certL5 N) N hn (by linarith) A _ _ _ rfl rfl ?_ (l2L A _ _ N hN rfl rfl)
    (l3L A _ _ N hN rfl rfl) (l4L A _ _ N hN rfl rfl) fun k => ?_
  · simp only [certL5]
    field_simp
  · rw [middle_eq A _ _ rfl rfl k]
    exact l5L A _ _ (A k) N hN

end AutoMath.RechtRe5
