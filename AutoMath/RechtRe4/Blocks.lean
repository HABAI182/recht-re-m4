module

public import Mathlib.Tactic.Linarith
public import AutoMath.RechtRe4.Certificate
public import AutoMath.RechtRe4.SumIdentities

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The blocks of the certificate

Each variable contributes a positive block. The blocks are split here by word length.
-/

@[expose] public section

open Finset

namespace AutoMath.RechtRe4

variable {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}

/-- The part of `blockM` of highest length, with middle factor `M`. -/
noncomputable def psi (c : Cert) (N : ℝ) (A : Fin n → R) (P Q M : R) : R :=
  c.g11 • ((P * P - Q) * M * (P * P - Q))
    + (N - 1)⁻¹ • (∑ x, (c.h00 • ((P - A x) * A x * M * (A x * (P - A x)))
          + c.h01 • ((P - A x) * A x * M * ((P - A x) * A x)
            + A x * (P - A x) * M * (A x * (P - A x)))
          + c.h11 • (A x * (P - A x) * M * ((P - A x) * A x))
          - (2 * (N - 1) / (N - 2) * c.r0) • ((A x * (P - A x) + (P - A x) * A x) * M *
              (A x * (P - A x) + (P - A x) * A x)))
      - (N⁻¹ * (c.h00 + 2 * c.h01 + c.h11)) • ((P * P - Q) * M * (P * P - Q)))
    + c.r0 • (∑ x, ∑ y, (A x * A y + A y * A x) * M * (A x * A y + A y * A x)
      - (4 : ℝ) • ∑ x, A x * A x * M * (A x * A x)
      + (4 / ((N - 1) * (N - 2))) • ((P * P - Q) * M * (P * P - Q)))

/-- The part of `blockA` of length four. -/
noncomputable def phi4 (c : Cert) (N : ℝ) (A : Fin n → R) (a p T : R) : R :=
  c.t12 • (p * a * (a * p) + p * a * a * p) + c.t13 • (p * a * (p * a) + a * p * a * p)
    + c.t14 • (p * a * T + T * a * p)
    + (N - 2)⁻¹ • (∑ x, (c.s01 • (A x * a * (a * A x) + A x * a * a * A x)
          + c.s02 • (A x * a * (A x * a) + a * A x * a * A x)
          + c.s03 • (A x * a * (A x * (p - A x)) + (p - A x) * A x * a * A x)
          + c.s04 • (A x * a * ((p - A x) * A x) + A x * (p - A x) * a * A x))
      - (c.s01 • (a * a * (a * a) + a * a * a * a) + c.s02 • (a * a * (a * a) + a * a * a * a)
          + c.s03 • (a * a * (a * (p - a)) + (p - a) * a * a * a)
          + c.s04 • (a * a * ((p - a) * a) + a * (p - a) * a * a))
      - (N - 1)⁻¹ • (c.s01 • (p * a * (a * p) + p * a * a * p)
          + c.s02 • (p * a * (p * a) + a * p * a * p)
          + (c.s03 + c.s04) • (p * a * T + T * a * p)))

/-- The part of `blockA` of length three. -/
noncomputable def phi3 (c : Cert) (N : ℝ) (A : Fin n → R) (a p T : R) : R :=
  c.t02 • (a * (a * p) + p * a * a) + c.t03 • (a * (p * a) + a * p * a)
    + c.t04 • (a * T + T * a) + c.t11 • (p * a * p)
    + (N - 2)⁻¹ • (c.s00 • (∑ x, A x * a * A x - a * a * a) - (N - 1)⁻¹ • c.s00 • (p * a * p))

/-- The summand of `phi5` attached to a single index. -/
noncomputable def sigma (c : Cert) (N : ℝ) (b a p : R) : R :=
  c.s11 • (b * a * a * (a * b)) + c.s12 • (b * a * a * (b * a) + a * b * a * (a * b))
    + c.s13 • (b * a * a * (b * (p - b)) + (p - b) * b * a * (a * b))
    + c.s14 • (b * a * a * ((p - b) * b) + b * (p - b) * a * (a * b))
    + c.s22 • (a * b * a * (b * a))
    + c.s23 • (a * b * a * (b * (p - b)) + (p - b) * b * a * (b * a))
    + c.s24 • (a * b * a * ((p - b) * b) + b * (p - b) * a * (b * a))
    + c.s33 • ((p - b) * b * a * (b * (p - b)))
    + c.s34 • ((p - b) * b * a * ((p - b) * b) + b * (p - b) * a * (b * (p - b)))
    + c.s44 • (b * (p - b) * a * ((p - b) * b))
    - (2 * (N - 2) / (N - 3) * c.r1) •
      ((b * (p - b) + (p - b) * b) * a * (b * (p - b) + (p - b) * b))

/-- The part of `blockA` of length five. -/
noncomputable def phi5 (c : Cert) (N : ℝ) (A : Fin n → R) (a p T : R) : R :=
  c.t22 • (p * a * a * (a * p)) + c.t23 • (p * a * a * (p * a) + a * p * a * (a * p))
    + c.t24 • (p * a * a * T + T * a * (a * p))
    + c.t33 • (a * p * a * (p * a)) + c.t34 • (a * p * a * T + T * a * (p * a))
    + c.t44 • (T * a * T)
    + (N - 2)⁻¹ • (∑ x, sigma c N (A x) a p - sigma c N a a p
      - (N - 1)⁻¹ • (c.s11 • (p * a * a * (a * p))
        + c.s12 • (p * a * a * (p * a) + a * p * a * (a * p))
        + (c.s13 + c.s14) • (p * a * a * T + T * a * (a * p))
        + c.s22 • (a * p * a * (p * a))
        + (c.s23 + c.s24) • (a * p * a * T + T * a * (p * a))
        + (c.s33 + 2 * c.s34 + c.s44) • (T * a * T)))
    + c.r1 • (∑ x, ∑ y, (A x * A y + A y * A x) * a * (A x * A y + A y * A x)
      - (2 : ℝ) • ∑ x, (A x * a + a * A x) * a * (A x * a + a * A x)
      - (4 : ℝ) • ∑ x, A x * A x * a * (A x * A x) + (8 : ℝ) • (a * a * a * (a * a))
      + (4 / ((N - 2) * (N - 3))) • (T * a * T))

/-- The contribution of the variable `a = A k`. -/
noncomputable def blockA (c : Cert) (N : ℝ) (A : Fin n → R) (k : Fin n) (p T : R) : R :=
  quad c.T ![1, p, p * A k, A k * p, T] ![1, p, A k * p, p * A k, T] (A k)
    + (N - 2)⁻¹ • ∑ x ∈ univ.erase k,
      quad c.S
        (![A x, A x * A k, A k * A x, (p - A x) * A x, A x * (p - A x)]
          - (N - 1)⁻¹ • ![p, p * A k, A k * p, T, T])
        (![A x, A k * A x, A x * A k, A x * (p - A x), (p - A x) * A x]
          - (N - 1)⁻¹ • ![p, A k * p, p * A k, T, T]) (A k)
    + c.r1 • ∑ x ∈ univ.erase k, ∑ y ∈ (univ.erase k).erase x,
      (A x * A y + A y * A x - (N - 1 - 2)⁻¹ • (A x * (p - A x) + (p - A x) * A x
            + (A y * (p - A y) + (p - A y) * A y)) + ((N - 1 - 1) * (N - 1 - 2))⁻¹ • (T + T))
        * A k *
      (A x * A y + A y * A x - (N - 1 - 2)⁻¹ • (A x * (p - A x) + (p - A x) * A x
            + (A y * (p - A y) + (p - A y) * A y)) + ((N - 1 - 1) * (N - 1 - 2))⁻¹ • (T + T))

/-- The contribution of the slack variable. -/
noncomputable def blockM (c : Cert) (N : ℝ) (A : Fin n → R) (P T M : R) : R :=
  quad c.G ![1, T] ![1, T] M
    + (N - 1)⁻¹ • ∑ x, quad c.H
        (![(P - A x) * A x, A x * (P - A x)] - N⁻¹ • ![T, T])
        (![A x * (P - A x), (P - A x) * A x] - N⁻¹ • ![T, T]) M
    + c.r0 • ∑ x, ∑ y ∈ univ.erase x,
      (A x * A y + A y * A x - (N - 2)⁻¹ • (A x * (P - A x) + (P - A x) * A x
            + (A y * (P - A y) + (P - A y) * A y)) + ((N - 1) * (N - 2))⁻¹ • (T + T))
        * M *
      (A x * A y + A y * A x - (N - 2)⁻¹ • (A x * (P - A x) + (P - A x) * A x
            + (A y * (P - A y) + (P - A y) * A y)) + ((N - 1) * (N - 2))⁻¹ • (T + T))

theorem double_mul_double (X M : R) : (X + X) * M * (X + X) = (4 : ℝ) • (X * M * X) := by
  simp only [add_mul, mul_add]
  module

theorem blockA_eq (c : Cert) (N : ℝ) (hn : (n : ℝ) = N) (hN : 4 ≤ N) (A : Fin n → R) (P Q : R)
    (hP : ∑ k, A k = P) (hQ : ∑ k, A k * A k = Q) (k : Fin n) (p T : R) (hp : p = P - A k)
    (hT : T = p * p - (Q - A k * A k)) :
    blockA c N A k p T = c.t00 • A k + c.t01 • (A k * p + p * A k) + phi3 c N A (A k) p T
      + phi4 c N A (A k) p T + phi5 c N A (A k) p T := by
  have h1 : N - 1 ≠ 0 := by linarith
  have h2 : N - 1 - 1 ≠ 0 := by linarith
  have h2' : N - 2 ≠ 0 := by linarith
  have h3 : N - 1 - 2 ≠ 0 := by linarith
  have h3' : N - 3 ≠ 0 := by linarith
  have hcard : (#(univ.erase k) : ℝ) = N - 1 := by
    rw [← hn, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin,
      Nat.cast_sub (by have := k.isLt; omega), Nat.cast_one]
  have e1 : ∑ x ∈ univ.erase k, A x = p := by rw [sum_erase_eq_sub (mem_univ k), hP, hp]
  have e2 : ∑ x ∈ univ.erase k, A x * A x = Q - A k * A k := by
    rw [sum_erase_eq_sub (mem_univ k), hQ]
  have e3 : ∑ x ∈ univ.erase k, A x * (p - A x) = T := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, e1, e2, hT]
  have e4 : ∑ x ∈ univ.erase k, (p - A x) * A x = T := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, e1, e2, hT]
  rw [blockA, quad_centered c.S _ _ (A k) _ (N - 1) hcard h1,
    pair_projection _ (fun x y => A x * A y + A y * A x) (fun x y => add_comm _ _) (A k) (N - 1)
      hcard h2 h3 (fun x => A x * (p - A x) + (p - A x) * A x) (T + T),
    pair_sum k fun x y => (A x * A y + A y * A x) * A k * (A x * A y + A y * A x)]
  · simp only [sum_erase_eq_sub (mem_univ k)]
    simp only [quad, Fin.sum_univ_five, Cert.T, Cert.S, Matrix.cons_val, phi3, phi4, phi5, sigma,
      double_mul_double, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib, ← smul_sum, one_mul,
      mul_one]
    match_scalars
    all_goals field_simp
    all_goals ring
  · intro x y
    rw [add_comm (A y * A x)]
  · intro x hx
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_erase_eq_sub hx, e1]
  · rw [sum_add_distrib, e3, e4]
  · ext i
    fin_cases i <;> simp [← mul_sum, ← sum_mul, e1, e3, e4]
  · ext i
    fin_cases i <;> simp [← mul_sum, ← sum_mul, e1, e3, e4]

theorem blockM_eq (c : Cert) (N : ℝ) (hn : (n : ℝ) = N) (hN : 4 ≤ N) (A : Fin n → R) (P Q : R)
    (hP : ∑ k, A k = P) (hQ : ∑ k, A k * A k = Q) (M : R) :
    blockM c N A P (P * P - Q) M = c.g00 • M + c.g01 • (M * (P * P - Q) + (P * P - Q) * M)
      + psi c N A P Q M := by
  have h0 : N ≠ 0 := by linarith
  have h1 : N - 1 ≠ 0 := by linarith
  have h2 : N - 2 ≠ 0 := by linarith
  have hcard : (#(univ : Finset (Fin n)) : ℝ) = N := by rw [← hn, card_univ, Fintype.card_fin]
  have e3 : ∑ x, A x * (P - A x) = P * P - Q := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP, hQ]
  have e4 : ∑ x, (P - A x) * A x = P * P - Q := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hP, hQ]
  rw [blockM, quad_centered c.H _ _ M _ N hcard h0,
    pair_projection _ (fun x y => A x * A y + A y * A x) (fun x y => add_comm _ _) M N
      hcard h1 h2 (fun x => A x * (P - A x) + (P - A x) * A x) (P * P - Q + (P * P - Q))]
  · simp only [sum_erase_eq_sub (mem_univ _)]
    simp only [quad, Fin.sum_univ_two, Cert.G, Cert.H, Matrix.cons_val, psi,
      double_mul_double, smul_add, smul_sub, sum_add_distrib, sum_sub_distrib, ← smul_sum, one_mul,
      mul_one]
    match_scalars
    all_goals field_simp
    ring
  · intro x hx
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_erase_eq_sub hx, hP]
  · rw [sum_add_distrib, e3, e4]
  · ext i
    fin_cases i <;> simp [e3, e4]
  · ext i
    fin_cases i <;> simp [e3, e4]

end AutoMath.RechtRe4
