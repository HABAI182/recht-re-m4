module

public import AutoMath.RechtRe4.UpperWords
public import AutoMath.RechtRe4.LowerWords

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The algebraic identity

`c • 1 ∓ ∑ A i₁ * A i₂ * A i₃ * A i₄`, summed over distinct indices, is the sum of the blocks of the
certificate, in every real algebra and for every `n ≥ 4`.
-/

@[expose] public section

open Finset

namespace AutoMath.RechtRe4

variable {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}

theorem psi_add (c : Cert) (N : ℝ) (A : Fin n → R) (P Q M M' : R) :
    psi c N A P Q (M + M') = psi c N A P Q M + psi c N A P Q M' := by
  have h : ∀ x y : R, x * (M + M') * y = x * M * y + x * M' * y := fun x y => by
    rw [mul_add, add_mul]
  simp only [psi, h, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib, ← smul_sum]
  module

/-- `psi` as an additive map of its middle factor. -/
noncomputable def psiHom (c : Cert) (N : ℝ) (A : Fin n → R) (P Q : R) : R →+ R :=
  AddMonoidHom.mk' (psi c N A P Q) (psi_add c N A P Q)

theorem psi_slack (c : Cert) (N : ℝ) (A : Fin n → R) (P Q : R) (hP : ∑ k, A k = P) :
    psi c N A P Q (1 - P) = psi c N A P Q 1 - ∑ k, psi c N A P Q (A k) := by
  have h := map_sub (psiHom c N A P Q) 1 (∑ k, A k)
  rw [map_sum, hP] at h
  exact h

/-- The sum of all blocks. -/
noncomputable def total (c : Cert) (N : ℝ) (A : Fin n → R) (P Q : R) : R :=
  blockM c N A P (P * P - Q) (1 - P)
    + N⁻¹ • ∑ k, blockA c N A k (P - A k) ((P - A k) * (P - A k) - (Q - A k * A k))

theorem total_eq (c : Cert) (N : ℝ) (hn : (n : ℝ) = N) (hN : 4 ≤ N) (A : Fin n → R) (P Q Z : R)
    (hP : ∑ k, A k = P) (hQ : ∑ k, A k * A k = Q) (h1 : N⁻¹ * c.t00 = c.g00)
    (h2 : N⁻¹ • ∑ k, c.t01 • (A k * (P - A k) + (P - A k) * A k) =
      -((2 * c.g01) • (P * P - Q)))
    (h3 : N⁻¹ • ∑ k, phi3 c N A (A k) (P - A k) ((P - A k) * (P - A k) - (Q - A k * A k)) =
      c.g01 • (P * (P * P - Q) + (P * P - Q) * P))
    (h4 : N⁻¹ • ∑ k, phi4 c N A (A k) (P - A k) ((P - A k) * (P - A k) - (Q - A k * A k))
      + psi c N A P Q 1 = Z)
    (h5 : ∀ a, N⁻¹ • phi5 c N A a (P - a) ((P - a) * (P - a) - (Q - a * a)) =
      psi c N A P Q a) :
    total c N A P Q = c.g00 • (1 : R) + Z := by
  have e1 : N⁻¹ • c.t00 • P = c.g00 • P := by rw [smul_smul, h1]
  have h5' : N⁻¹ • ∑ k, phi5 c N A (A k) (P - A k)
      ((P - A k) * (P - A k) - (Q - A k * A k)) = ∑ k, psi c N A P Q (A k) := by
    rw [smul_sum]
    exact sum_congr rfl fun k _ => h5 (A k)
  rw [total, blockM_eq c N hn hN A P Q hP hQ, psi_slack c N A P Q hP,
    sum_congr rfl fun k _ => blockA_eq c N hn hN A P Q hP hQ k _ _ rfl rfl]
  simp only [sum_add_distrib (s := univ), smul_add N⁻¹]
  rw [← smul_sum (r := c.t00), hP, e1, h2, h3, h5', ← h4, sub_mul 1 P, mul_sub _ 1 P, one_mul,
    mul_one]
  module

theorem upper_identity (N : ℝ) (hn : (n : ℝ) = N) (hN : 4 ≤ N) (A : Fin n → R) :
    total (certU N) N A (∑ k, A k) (∑ k, A k * A k) =
      ((N - 3) * (N - 2) * (N - 1) / N ^ 3) • (1 : R)
        - ∑ f : Fin 4 ↪ Fin n, A (f 0) * A (f 1) * A (f 2) * A (f 3) := by
  have h0 : N ≠ 0 := by linarith
  rw [sub_eq_add_neg]
  refine total_eq (certU N) N hn hN A _ _ _ rfl rfl ?_ (l2U A _ _ N hN rfl rfl)
    (l3U A _ _ N hN rfl rfl) (l4U A _ _ N hN rfl rfl) fun a => l5U A _ _ a N hN
  simp only [certU]
  field_simp

theorem lower_identity (N : ℝ) (hn : (n : ℝ) = N) (hN : 4 ≤ N) (A : Fin n → R) :
    total (certL N) N A (∑ k, A k) (∑ k, A k * A k) =
      ((N - 3) * (N - 2) * (N - 1) / N ^ 3) • (1 : R)
        + ∑ f : Fin 4 ↪ Fin n, A (f 0) * A (f 1) * A (f 2) * A (f 3) := by
  have h0 : N ≠ 0 := by linarith
  refine total_eq (certL N) N hn hN A _ _ _ rfl rfl ?_ (l2L A _ _ N hN rfl rfl)
    (l3L A _ _ N hN rfl rfl) (l4L A _ _ N hN rfl rfl) fun a => l5L A _ _ a N hN
  simp only [certL]
  field_simp

end AutoMath.RechtRe4
