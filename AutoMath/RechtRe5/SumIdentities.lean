module

public import AutoMath.RechtRe4.SumIdentities

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Sums over five distinct indices, split at the middle letter

The sum over ordered quintuples of distinct indices is the sum over `k` of `middle A k`, the part in
which `A k` is the third factor. Each part is written with iterated sums over all indices.
-/

@[expose] public section

open Finset

namespace AutoMath.RechtRe5

open RechtRe4

variable {R : Type*} [Ring R] {n : ℕ}

/-- The family `A` with the entry at `k` replaced by zero. -/
def drop (A : Fin n → R) (k : Fin n) (i : Fin n) : R := if i = k then 0 else A i

/-- The part of the sum over distinct quintuples with third index `k`. -/
def middle (A : Fin n → R) (k : Fin n) : R :=
  ∑ i, ∑ j, ∑ l, ∑ m, if i ≠ j ∧ i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m then
    drop A k i * drop A k j * A k * (drop A k l * drop A k m) else 0

/-- The sum over injective maps `Fin 5 → Fin n` as an iterated sum. -/
theorem sum_embedding5 (F : Fin n → Fin n → Fin n → Fin n → Fin n → R) :
    ∑ f : Fin 5 ↪ Fin n, F (f 0) (f 1) (f 2) (f 3) (f 4) =
      ∑ k, ∑ i, ∑ j, ∑ l, ∑ m,
        if (i ≠ j ∧ i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m) ∧ i ≠ k ∧ j ≠ k ∧ l ≠ k ∧ m ≠ k
        then F i j k l m else 0 := by
  simp only [← Fintype.sum_prod_type']
  rw [← sum_filter]
  refine sum_bij (fun f _ => (f 2, f 0, f 1, f 3, f 4)) ?_ ?_ ?_ ?_
  · intro f _
    simp [f.injective.eq_iff]
  · intro f _ g _ h
    simp only [Prod.mk.injEq] at h
    ext x
    fin_cases x <;> simp [h]
  · rintro ⟨k, i, j, l, m⟩ h
    simp only [mem_filter, mem_univ, true_and] at h
    refine ⟨⟨![i, j, k, l, m], ?_⟩, mem_univ _, rfl⟩
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  · intro f _
    rfl

theorem sum_middle (A : Fin n → R) :
    ∑ f : Fin 5 ↪ Fin n, A (f 0) * A (f 1) * A (f 2) * A (f 3) * A (f 4) = ∑ k, middle A k := by
  rw [sum_embedding5 fun i j k l m => A i * A j * A k * A l * A m]
  refine sum_congr rfl fun k _ => ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
    sum_congr rfl fun m _ => ?_
  by_cases h : i ≠ j ∧ i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m
  · by_cases hi : i = k
    · simp [drop, hi]
    by_cases hj : j = k
    · simp [drop, hj]
    by_cases hl : l = k
    · simp [drop, hl]
    by_cases hm : m = k
    · simp [drop, hm]
    rw [ite_eq_left h, ite_eq_left ⟨h, hi, hj, hl, hm⟩]
    simp only [drop, hi, hj, hl, hm, ite_false, mul_assoc]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.1]

/-- A sum of values of a function vanishing at zero, over the family with one entry removed. -/
theorem sum_drop (A : Fin n → R) (k : Fin n) (f : R → R) (hf : f 0 = 0) :
    ∑ x, f (drop A k x) = ∑ x, f (A x) - f (A k) := by
  rw [← sum_erase_eq_sub (mem_univ k), ← sum_erase_add _ _ (mem_univ k)]
  simp only [drop, ite_true, hf, add_zero]
  exact sum_congr rfl fun x hx => by rw [ite_eq_right (ne_of_mem_erase hx)]

variable [Algebra ℝ R]

/-- The word `b * (p - b) + (p - b) * b`: all products of two distinct letters, one of them `b`. -/
def star2 (p b : R) : R := b * (p - b) + (p - b) * b

/-- The closed form of `middle`, with `a = A k`, `p` the sum of the other letters and `T` the sum of
the products of two distinct other letters. -/
noncomputable def delta (A : Fin n → R) (a p T : R) : R :=
  T * a * T - (∑ x, star2 p (A x) * a * star2 p (A x) - star2 p a * a * star2 p a)
    + (1 / 2 : ℝ) • (∑ x, ∑ y, (A x * A y + A y * A x) * a * (A x * A y + A y * A x)
      - (2 : ℝ) • ∑ x, (A x * a + a * A x) * a * (A x * a + a * A x)
      - (4 : ℝ) • ∑ x, A x * A x * a * (A x * A x) + (8 : ℝ) • (a * a * a * (a * a)))

/-- Inclusion–exclusion for two distinct letters on each side of `M`. -/
theorem distinct_mid (B : Fin n → R) (M p q : R) (hp : ∑ k, B k = p) (hq : ∑ k, B k * B k = q) :
    (∑ i, ∑ j, ∑ l, ∑ m, if i ≠ j ∧ i ≠ l ∧ i ≠ m ∧ j ≠ l ∧ j ≠ m ∧ l ≠ m then
      B i * B j * M * (B l * B m) else 0) =
      (p * p - q) * M * (p * p - q) - ∑ x, star2 p (B x) * M * star2 p (B x)
        + (1 / 2 : ℝ) • (∑ x, ∑ y, (B x * B y + B y * B x) * M * (B x * B y + B y * B x)
          - (4 : ℝ) • ∑ x, B x * B x * M * (B x * B x)) := by
  have e1 : ∀ Z, ∑ x, B x * (B x * Z) = q * Z := sum_sq_mul hq
  have s1 : ∑ x, ∑ y, B y * (B x * (M * (B y * B x))) =
      ∑ x, ∑ y, B x * (B y * (M * (B x * B y))) := sum_comm
  have s2 : ∑ x, ∑ y, B y * (B x * (M * (B x * B y))) =
      ∑ x, ∑ y, B x * (B y * (M * (B y * B x))) := sum_comm
  simp only [distinct_expand fun i j l m => B i * B j * M * (B l * B m), sum_add_distrib,
    sum_sub_distrib, ← smul_sum, sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, ite_true]
  simp only [star2, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, ← sum_mul, hp, hq, e1, s1, s2]
  match_scalars <;> ring

theorem middle_eq (A : Fin n → R) (P Q : R) (hP : ∑ k, A k = P) (hQ : ∑ k, A k * A k = Q)
    (k : Fin n) : middle A k =
      delta A (A k) (P - A k) ((P - A k) * (P - A k) - (Q - A k * A k)) := by
  have hp : ∑ x, drop A k x = P - A k := by rw [sum_drop A k (fun b => b) rfl, hP]
  have hq : ∑ x, drop A k x * drop A k x = Q - A k * A k := by
    rw [sum_drop A k (fun b => b * b) (mul_zero 0), hQ]
  rw [middle, distinct_mid _ _ _ _ hp hq, delta]
  have h1 := sum_drop A k (fun b => star2 (P - A k) b * A k * star2 (P - A k) b) (by
    simp [star2])
  have h2 := sum_drop A k (fun b => b * b * A k * (b * b)) (by simp)
  have h3 : ∀ x, ∑ y, (x * drop A k y + drop A k y * x) * A k * (x * drop A k y + drop A k y * x) =
      ∑ y, (x * A y + A y * x) * A k * (x * A y + A y * x)
        - (x * A k + A k * x) * A k * (x * A k + A k * x) := fun x =>
    sum_drop A k (fun b => (x * b + b * x) * A k * (x * b + b * x)) (by simp)
  have h4 := sum_drop A k (fun b => ∑ y, (b * A y + A y * b) * A k * (b * A y + A y * b)
    - (b * A k + A k * b) * A k * (b * A k + A k * b)) (by simp)
  have h5 : ∑ y, (A k * A y + A y * A k) * A k * (A k * A y + A y * A k) =
      ∑ y, (A y * A k + A k * A y) * A k * (A y * A k + A k * A y) := by simp only [add_comm]
  simp only [h1, h2, h3, h4, h5, sum_sub_distrib]
  simp only [mul_add, add_mul, mul_assoc]
  match_scalars <;> ring

end AutoMath.RechtRe5
