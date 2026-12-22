module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Module

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Finite sums over distinct indices in a noncommutative algebra

Centering of families, projection of symmetric families of pairs, and inclusion–exclusion for sums
over four distinct indices.
-/

@[expose] public section

open Finset

namespace AutoMath.RechtRe4
variable {R : Type*} [Ring R] [Algebra ℝ R] {ι : Type*}

/-- The sesquilinear expression with coefficients `G`. -/
def quad {m : ℕ} (G : Fin m → Fin m → ℝ) (u v : Fin m → R) (M : R) : R :=
  ∑ i, ∑ j, G i j • (u i * M * v j)

theorem quad_centered {m : ℕ} (G : Fin m → Fin m → ℝ) (u v : ι → Fin m → R) (M : R)
    (O : Finset ι) (N : ℝ) (hN : (#O : ℝ) = N) (h0 : N ≠ 0) (U V : Fin m → R)
    (hU : ∑ x ∈ O, u x = U) (hV : ∑ x ∈ O, v x = V) :
    ∑ x ∈ O, quad G (u x - N⁻¹ • U) (v x - N⁻¹ • V) M =
      ∑ x ∈ O, quad G (u x) (v x) M - N⁻¹ • quad G U V M := by
  have key : ∀ i j, ∑ x ∈ O, G i j • ((u x i - N⁻¹ • U i) * M * (v x j - N⁻¹ • V j)) =
      ∑ x ∈ O, G i j • (u x i * M * v x j) - N⁻¹ • G i j • (U i * M * V j) := by
    intro i j
    have hUi : ∑ x ∈ O, u x i = U i := by rw [← hU, Finset.sum_apply]
    have hVj : ∑ x ∈ O, v x j = V j := by rw [← hV, Finset.sum_apply]
    have e1 : ∑ x ∈ O, u x i * M * V j = U i * M * V j := by rw [← hUi, sum_mul, sum_mul]
    have e2 : ∑ x ∈ O, U i * M * v x j = U i * M * V j := by rw [← hVj, mul_sum]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, sum_sub_distrib,
      ← smul_sum, e1, e2, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hN]
    match_scalars <;> field_simp
    ring
  simp only [quad, smul_sum, Pi.sub_apply, Pi.smul_apply]
  rw [sum_comm, sum_comm (s := O), ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_comm (s := O), ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => key i j

omit [Algebra ℝ R] in
theorem sum_offDiag_swap [DecidableEq ι] (O : Finset ι) (f : ι → ι → R) :
    ∑ x ∈ O, ∑ y ∈ O.erase x, f x y = ∑ x ∈ O, ∑ y ∈ O.erase x, f y x :=
  sum_comm' fun x y => by simp only [mem_erase]; tauto

theorem pair_projection [DecidableEq ι] (O : Finset ι) (X : ι → ι → R) (hX : ∀ x y, X x y = X y x)
    (M : R) (N : ℝ) (hN : (#O : ℝ) = N) (h1 : N - 1 ≠ 0) (h2 : N - 2 ≠ 0) (s : ι → R) (t : R)
    (hs : ∀ x ∈ O, ∑ y ∈ O.erase x, X x y = s x) (ht : ∑ x ∈ O, s x = t) :
    ∑ x ∈ O, ∑ y ∈ O.erase x,
      (X x y - (N - 2)⁻¹ • (s x + s y) + ((N - 1) * (N - 2))⁻¹ • t) * M *
        (X x y - (N - 2)⁻¹ • (s x + s y) + ((N - 1) * (N - 2))⁻¹ • t) =
      ∑ x ∈ O, ∑ y ∈ O.erase x, X x y * M * X x y
        - (2 / (N - 2)) • ∑ x ∈ O, s x * M * s x + ((N - 1) * (N - 2))⁻¹ • (t * M * t) := by
  have hcard : ∀ x ∈ O, (#(O.erase x) : ℝ) = N - 1 := by
    intro x hx
    rw [← hN, ← card_erase_add_one hx]
    push_cast
    ring
  have a1 : ∑ x ∈ O, ∑ y ∈ O.erase x, X x y * M * s x = ∑ x ∈ O, s x * M * s x :=
    sum_congr rfl fun x hx => by rw [← sum_mul, ← sum_mul, hs x hx]
  have a2 : ∑ x ∈ O, ∑ y ∈ O.erase x, X x y * M * s y = ∑ x ∈ O, s x * M * s x := by
    rw [sum_offDiag_swap, ← a1]
    simp only [hX]
  have a3 : ∑ x ∈ O, ∑ y ∈ O.erase x, s x * M * X x y = ∑ x ∈ O, s x * M * s x :=
    sum_congr rfl fun x hx => by rw [← mul_sum, hs x hx]
  have a4 : ∑ x ∈ O, ∑ y ∈ O.erase x, s y * M * X x y = ∑ x ∈ O, s x * M * s x := by
    rw [sum_offDiag_swap, ← a3]
    simp only [hX]
  have b1 : ∑ x ∈ O, ∑ y ∈ O.erase x, X x y * M * t = t * M * t := by
    conv_rhs => rw [← ht, sum_mul, sum_mul, ht]
    exact sum_congr rfl fun x hx => by rw [← sum_mul, ← sum_mul, hs x hx]
  have b2 : ∑ x ∈ O, ∑ y ∈ O.erase x, t * M * X x y = t * M * t := by
    conv_rhs => rw [← ht, mul_sum, ht]
    exact sum_congr rfl fun x hx => by rw [← mul_sum, hs x hx]
  have c1 : ∀ f : ι → R, ∑ x ∈ O, ∑ _y ∈ O.erase x, f x = (N - 1) • ∑ x ∈ O, f x := by
    intro f
    rw [smul_sum]
    exact sum_congr rfl fun x hx => by
      rw [sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard x hx]
  have c2 : ∀ f : ι → R, ∑ x ∈ O, ∑ y ∈ O.erase x, f y = (N - 1) • ∑ x ∈ O, f x := by
    intro f
    rw [sum_offDiag_swap, c1]
  have d1 : ∑ x ∈ O, ∑ y ∈ O.erase x, s x * M * s y = t * M * t - ∑ x ∈ O, s x * M * s x := by
    conv_rhs => rw [← ht, sum_mul, sum_mul, ← sum_sub_distrib, ht]
    exact sum_congr rfl fun x hx => by rw [← mul_sum, sum_erase_eq_sub hx, ht, mul_sub]
  have d2 : ∑ x ∈ O, ∑ y ∈ O.erase x, s y * M * s x = t * M * t - ∑ x ∈ O, s x * M * s x := by
    rw [sum_offDiag_swap, d1]
  have e1 : ∑ x ∈ O, s x * M * t = t * M * t := by rw [← sum_mul, ← sum_mul, ht]
  have e2 : ∑ x ∈ O, t * M * s x = t * M * t := by rw [← mul_sum, ht]
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add,
      sum_sub_distrib, sum_add_distrib, ← smul_sum, a1, a2, a3, a4, b1, b2, d1, d2,
      c1 fun x => s x * M * s x, c2 fun x => s x * M * s x, c1 fun x => s x * M * t,
      c2 fun x => s x * M * t, c1 fun x => t * M * s x, c2 fun x => t * M * s x,
      c1 fun _ => t * M * t, e1, e2]
  simp only [sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hN]
  match_scalars <;> field_simp <;> ring

theorem pair_sum {n : ℕ} (k : Fin n) (F : Fin n → Fin n → R) (hF : ∀ x y, F x y = F y x) :
    ∑ x ∈ univ.erase k, ∑ y ∈ (univ.erase k).erase x, F x y =
      ∑ x, ∑ y, F x y - (2 : ℝ) • ∑ x, F x k - ∑ x, F x x + (2 : ℝ) • F k k := by
  have h : ∀ x ∈ univ.erase k, ∑ y ∈ (univ.erase k).erase x, F x y =
      ∑ y, F x y - F x k - F x x := by
    intro x hx
    rw [sum_erase_eq_sub hx, sum_erase_eq_sub (mem_univ k)]
  rw [sum_congr rfl h, sum_erase_eq_sub (mem_univ k), sum_sub_distrib, sum_sub_distrib]
  simp only [hF k]
  module

variable {n : ℕ}

theorem distinct_expand (F : Fin n → Fin n → Fin n → Fin n → R) (i j k l : Fin n) :
    (if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then F i j k l else 0) =
      F i j k l
      - (if j = i then F i i k l else 0) - (if k = j then F i j j l else 0)
      - (if l = k then F i j k k else 0) - (if k = i then F i j i l else 0)
      - (if l = j then F i j k j else 0) - (if l = i then F i j k i else 0)
      + (if j = i then if l = k then F i i k k else 0 else 0)
      + (if k = i then if l = j then F i j i j else 0 else 0)
      + (if k = j then if l = i then F i j j i else 0 else 0)
      + (2 : ℝ) • (if j = i then if k = i then F i i i l else 0 else 0)
      + (2 : ℝ) • (if j = i then if l = i then F i i k i else 0 else 0)
      + (2 : ℝ) • (if k = i then if l = i then F i j i i else 0 else 0)
      + (2 : ℝ) • (if k = j then if l = j then F i j j j else 0 else 0)
      - (6 : ℝ) • (if j = i then if k = i then if l = i then F i i i i else 0 else 0 else 0) := by
  by_cases h1 : j = i
  · subst h1
    by_cases h2 : k = j
    · subst h2
      by_cases h3 : l = k
      · subst h3
        simp only [ne_eq, not_true_eq_false, false_and, ite_false, ite_true]
        module
      · simp only [ne_eq, not_true_eq_false, false_and, ite_false, ite_true, h3]
        module
    · by_cases h3 : l = j
      · subst h3
        simp only [ne_eq, not_true_eq_false, false_and, ite_false, ite_true, h2, Ne.symm h2]
        module
      · by_cases h4 : l = k <;>
          simp only [ne_eq, not_true_eq_false, false_and, ite_false, ite_true, h2, h3, h4] <;>
          module
  · by_cases h2 : k = i
    · subst h2
      by_cases h3 : l = k
      · subst h3
        simp only [ne_eq, not_true_eq_false, and_false, ite_false, ite_true, h1,
          Ne.symm h1]
        module
      · by_cases h4 : l = j <;>
          simp only [ne_eq, not_true_eq_false, false_and, and_false, ite_false, ite_true, h1, h3,
            h4,
            Ne.symm h1] <;>
          module
    · by_cases h3 : k = j
      · subst h3
        by_cases h4 : l = i
        · subst h4
          simp only [ne_eq, not_true_eq_false, false_and, and_false, ite_false, ite_true, h1,
            Ne.symm h1]
          module
        · by_cases h5 : l = k <;>
            simp only [ne_eq, not_true_eq_false, false_and, and_false, ite_false, ite_true, h1, h4,
              h5] <;>
            module
      · by_cases h4 : l = i
        · subst h4
          simp only [ne_eq, not_true_eq_false, false_and, and_false, ite_false, ite_true, h1, h2,
            h3,
            Ne.symm h1, Ne.symm h2]
          module
        · by_cases h5 : l = j
          · subst h5
            simp only [ne_eq, not_true_eq_false, false_and, and_false, ite_false, ite_true, h1, h2,
              h3, Ne.symm h3]
            module
          · by_cases h6 : l = k
            · subst h6
              simp only [ne_eq, not_true_eq_false, and_false, ite_false, ite_true, h1, h2, h3]
              module
            · simp only [ne_eq, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5,
                Ne.symm h6, not_false_eq_true, and_self, ite_false, ite_true, h1, h2, h3, h4, h5,
                  h6]
              module

omit [Algebra ℝ R] in
/-- The sum over injective maps as an iterated sum. -/
theorem sum_embedding (F : Fin n → Fin n → Fin n → Fin n → R) :
    ∑ f : Fin 4 ↪ Fin n, F (f 0) (f 1) (f 2) (f 3) =
      ∑ i, ∑ j, ∑ k, ∑ l,
        if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then F i j k l else 0 := by
  simp only [← Fintype.sum_prod_type']
  rw [← sum_filter]
  refine sum_bij (fun f _ => (f 0, f 1, f 2, f 3)) ?_ ?_ ?_ ?_
  · intro f _
    simp [f.injective.eq_iff]
  · intro f _ g _ h
    simp only [Prod.mk.injEq] at h
    ext x
    fin_cases x <;> simp [h]
  · rintro ⟨i, j, k, l⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    refine ⟨⟨![i, j, k, l], ?_⟩, mem_univ _, rfl⟩
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  · intro f _
    rfl

omit [Algebra ℝ R] in
theorem sum_sq_mul {A : Fin n → R} {Q : R} (hQ : ∑ k, A k * A k = Q) (Z : R) :
    ∑ k, A k * (A k * Z) = Q * Z := by
  simp only [← mul_assoc, ← sum_mul, hQ]

omit [Algebra ℝ R] in
theorem sum_mid_mul (A : Fin n → R) (Y Z : R) :
    ∑ k, A k * (Y * (A k * Z)) = (∑ k, A k * (Y * A k)) * Z := by
  simp only [sum_mul, mul_assoc]

omit [Algebra ℝ R] in
theorem sum_cube_mul (A : Fin n → R) (Z : R) :
    ∑ k, A k * (A k * (A k * Z)) = (∑ k, A k * (A k * A k)) * Z := by
  simp only [sum_mul, mul_assoc]

/-- Inclusion–exclusion for the sum over quadruples of distinct indices. -/
theorem distinct_sum (A : Fin n → R) (P Q : R) (hP : ∑ k, A k = P) (hQ : ∑ k, A k * A k = Q) :
    ∑ f : Fin 4 ↪ Fin n, A (f 0) * A (f 1) * A (f 2) * A (f 3) =
      P * (P * (P * P)) - Q * (P * P) - P * (Q * P) - P * (P * Q)
      - (∑ k, A k * (P * A k)) * P - P * ∑ k, A k * (P * A k) - ∑ k, A k * (P * (P * A k))
      + Q * Q + ∑ k, ∑ x, A k * (A x * (A k * A x)) + ∑ k, A k * (Q * A k)
      + (2 : ℝ) • ((∑ k, A k * (A k * A k)) * P) + (2 : ℝ) • ∑ k, A k * (A k * (P * A k))
      + (2 : ℝ) • ∑ k, A k * (P * (A k * A k)) + (2 : ℝ) • (P * ∑ k, A k * (A k * A k))
      - (6 : ℝ) • ∑ k, A k * (A k * (A k * A k)) := by
  simp only [mul_assoc]
  rw [sum_embedding fun i j k l => A i * (A j * (A k * A l))]
  simp only [distinct_expand fun i j k l => A i * (A j * (A k * A l)), sum_add_distrib,
    sum_sub_distrib, ← smul_sum, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true,
    ← mul_sum, ← sum_mul, hP, hQ, sum_sq_mul hQ, sum_mid_mul, sum_cube_mul]

omit [Algebra ℝ R] in
theorem mid_sum {A : Fin n → R} {P : R} (hP : ∑ k, A k = P) (f : Fin n → R) :
    ∑ k, ∑ x, A x * (A k * f x) = ∑ x, A x * (P * f x) := by
  rw [sum_comm]
  simp only [← mul_sum, ← sum_mul, hP]

omit [Algebra ℝ R] in
theorem mid_sum' {A : Fin n → R} {P : R} (hP : ∑ k, A k = P) (f : Fin n → R) :
    ∑ k, ∑ x, A x * (A x * (A k * f x)) = ∑ x, A x * (A x * (P * f x)) := by
  rw [sum_comm]
  simp only [← mul_sum, ← sum_mul, hP]

omit [Algebra ℝ R] in
theorem mid_sum'' {A : Fin n → R} {P : R} (hP : ∑ k, A k = P) (f : Fin n → R) :
    ∑ k, ∑ x, A x * (P * (A k * f x)) = ∑ x, A x * (P * (P * f x)) := by
  rw [sum_comm]
  simp only [← mul_sum, ← sum_mul, hP]

omit [Algebra ℝ R] in
theorem mid_sq {A : Fin n → R} {Q : R} (hQ : ∑ k, A k * A k = Q) :
    ∑ k, ∑ x, A x * (A k * (A k * A x)) = ∑ x, A x * (Q * A x) := by
  rw [sum_comm]
  simp only [← mul_sum, sum_sq_mul hQ]

omit [Algebra ℝ R] in
theorem alt_comm (A : Fin n → R) :
    ∑ x, (∑ k, A k * (A x * A k)) * A x = ∑ x, A x * ∑ k, A k * (A x * A k) := by
  simp only [sum_mul, mul_sum, mul_assoc]
  exact sum_comm

end AutoMath.RechtRe4
