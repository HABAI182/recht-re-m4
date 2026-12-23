module

public import AutoMath.WeakVarAllK.Packed
public import Mathlib.Algebra.Order.Ring.Pow

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The exact check of one value of `n`

For fixed `M = n - 2` one pass over `r` decides the criterion `not_holds_of_gain` for all `k` in an
interval `61 ≤ k ≤ kmax`. The gain `e r` and the bound `q r` are rounded to multiples of
`1 / 10 ^ 15` in the unfavourable direction. The powers of `1 - 57 / (500 k)` are replaced by the
first four terms of the binomial expansion, so only four sums of the `e r` are needed.
-/

@[expose] public section

open Finset

namespace AutoMath.WeakVarAllK

/-- The value `f x`. The case distinction makes the kernel evaluate `x` first. -/
def forceN (x : ℕ) (f : ℕ → Bool) : Bool :=
  match x with
  | 0 => f 0
  | m + 1 => f (m + 1)

theorem forceN_eq (x : ℕ) (f : ℕ → Bool) : forceN x f = f x := by
  rcases x with _ | _ <;> rfl

/-- The value `f x`. The case distinction makes the kernel evaluate `x` first. -/
def forceZ (x : ℤ) (f : ℤ → Bool) : Bool :=
  match x with
  | .ofNat m => forceN m fun m => f (.ofNat m)
  | .negSucc m => forceN m fun m => f (.negSucc m)

theorem forceZ_eq (x : ℤ) (f : ℤ → Bool) : forceZ x f = f x := by
  rcases x with _ | _ <;> rw [forceZ, forceN_eq]

/-- A lower bound for `10 ^ 15` times the gain, where `b` is the digit from the packed row. -/
def eR (M D den b r : ℕ) : ℤ :=
  ((10 ^ 15 * (M - r) * (M + 2) ^ (r + 1) * (b - den * 5329 ^ r) /
      (M ^ (r + 1) * den * 4177 ^ r) : ℕ) : ℤ) -
    (10 ^ 15 * (M + 1) + (10 ^ 15 * 2 * r * D / (5 * M) + 1) : ℕ)

/-- An upper bound for `10 ^ 15` times the first moment, where `b` is the digit from the packed
row and `1 - de / 10 ^ 5` is a lower bound for the scale `h`. -/
def qR (den de b r : ℕ) : ℤ :=
  if den * 73 ^ r ≤ b then ((10 ^ 15 * (b - den * 73 ^ r) / (den * 64 ^ r) + 1 : ℕ) : ℤ)
  else -((10 ^ 15 * (den * 73 ^ r - b) * (10 ^ 5 - (r + 1) * de) /
    (den * 64 ^ r * 10 ^ 5) : ℕ) : ℤ)

/-- The final comparison for one `k`. -/
def finOk (k : ℕ) (s₀ s₁ s₂ s₃ q₁ : ℤ) : Bool :=
  decide (6 * 4177 * (500 * k) ^ 3 * (64 * (k - 1) * 10 ^ 15 + 9 * q₁) <
    657 * 32 * (6 * (500 * k) ^ 3 * s₀ - 6 * 57 * (500 * k) ^ 2 * s₁ +
      3 * 57 ^ 2 * (500 * k) * s₂ - 57 ^ 3 * s₃))

/-- One pass over `r`. -/
def loop (M D den T T' de : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, _, _, _, _, _, _, _, _, _, _, _ => true
  | f + 1, r, B, C, B', C', s₀, s₁, s₂, s₃, qq, q₁ =>
    forceZ (eR M D den (B % T) r) fun e => forceZ (qR den de (B' % T') r) fun q =>
    forceZ (s₀ + e) fun s₀ => forceZ (s₁ + (r + 1) * e) fun s₁ =>
    forceZ (s₂ + (r + 1) * r * e) fun s₂ => forceZ (s₃ + (r + 1) * r * (r - 1) * e) fun s₃ =>
    forceZ (q₁ + qq) fun q₁ => forceZ (qq + q) fun qq =>
    decide (0 ≤ e) && ((decide (r + 2 < 61) || finOk (r + 2) s₀ s₁ s₂ s₃ q₁) &&
      forceN (4177 * B + 1152 * C) fun B₁ => forceN (4177 * (B / T) + 1152 * C) fun C₁ =>
      forceN (9 * B' + 64 * C') fun B₂ => forceN (9 * (B' / T') + 64 * C') fun C₂ =>
      loop M D den T T' de f (r + 1) B₁ C₁ B₂ C₂ s₀ s₁ s₂ s₃ qq q₁)

/-- What `loop` establishes. -/
theorem loop_sound {M D den T T' de : ℕ} {B₀ C₀ B₀' C₀' : ℕ} (E Q : ℕ → ℤ)
    (hE : ∀ r, E r = eR M D den ((tb T 4177 1152 B₀ C₀ r).1 % T) r)
    (hQ : ∀ r, Q r = qR den de ((tb T' 9 64 B₀' C₀' r).1 % T') r) (f : ℕ) :
    ∀ r : ℕ, loop M D den T T' de f r (tb T 4177 1152 B₀ C₀ r).1 (tb T 4177 1152 B₀ C₀ r).2
      (tb T' 9 64 B₀' C₀' r).1 (tb T' 9 64 B₀' C₀' r).2 (∑ i ∈ range r, E i)
      (∑ i ∈ range r, (i + 1) * E i) (∑ i ∈ range r, (i + 1) * i * E i)
      (∑ i ∈ range r, (i + 1) * i * (i - 1) * E i) (∑ i ∈ range r, Q i)
      (∑ i ∈ range r, ((r : ℤ) - 1 - i) * Q i) = true →
    ∀ i < f, 0 ≤ E (r + i) ∧ (61 ≤ r + i + 2 → finOk (r + i + 2) (∑ i ∈ range (r + i + 1), E i)
      (∑ i ∈ range (r + i + 1), (i + 1) * E i) (∑ i ∈ range (r + i + 1), (i + 1) * i * E i)
      (∑ i ∈ range (r + i + 1), (i + 1) * i * (i - 1) * E i)
      (∑ j ∈ range (r + i + 1), (((r + i + 1 : ℕ) : ℤ) - 1 - j) * Q j) = true) := by
  induction f with
  | zero => exact fun r _ i hi => absurd hi (Nat.not_lt_zero i)
  | succ f ih =>
    intro r h
    simp only [loop, forceZ_eq, forceN_eq] at h
    rw [← hE, ← hQ] at h
    have e0 : ∑ i ∈ range r, ((r : ℤ) - 1 - i) * Q i + ∑ i ∈ range r, Q i =
        ∑ i ∈ range (r + 1), (((r + 1 : ℕ) : ℤ) - 1 - i) * Q i := by
      rw [sum_range_succ, ← sum_add_distrib]
      push_cast
      rw [show ((r : ℤ) + 1 - 1 - r) * Q r = 0 by ring, add_zero]
      exact sum_congr rfl fun i _ => by ring
    rw [e0, ← sum_range_succ E, ← sum_range_succ Q,
      ← sum_range_succ (fun i : ℕ => ((i : ℤ) + 1) * E i),
      ← sum_range_succ (fun i : ℕ => ((i : ℤ) + 1) * i * E i),
      ← sum_range_succ (fun i : ℕ => ((i : ℤ) + 1) * i * (i - 1) * E i)] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h4 := ih (r + 1) h3
    intro i hi
    rcases i with _ | i
    · exact ⟨h1, fun h => h2.resolve_left (by omega)⟩
    · have := h4 i (by omega)
      rw [show r + (i + 1) = r + 1 + i by ring]
      exact this

/-- The binomial expansion up to the third order. -/
theorem cubic_le_pow {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (i : ℕ) :
    1 - i * x + i * (i - 1) / 2 * x ^ 2 - i * (i - 1) * (i - 2) / 6 * x ^ 3 ≤ (1 - x) ^ i := by
  have h2 : ∀ i : ℕ, 1 - i * x ≤ (1 - x) ^ i := fun i => by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -x) i
    rw [← sub_eq_add_neg] at this
    linarith
  have h3 : ∀ i : ℕ, (1 - x) ^ i ≤ 1 - i * x + i * (i - 1) / 2 * x ^ 2 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := mul_le_mul_of_nonneg_left (h2 i) h0
      rw [pow_succ (1 - x) i]
      push_cast
      linarith
  induction i with
  | zero => simp
  | succ i ih =>
    have := mul_le_mul_of_nonneg_left (h3 i) h0
    rw [pow_succ (1 - x) i]
    push_cast
    linarith

/-- The common denominator of the `E_{2 j}`. -/
def denom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => denom p i * (p - 2 * i)

/-- The check for `n = M + 2` and all `k` with `61 ≤ k ≤ kmax`. -/
def rowOk (M de kmax : ℕ) : Bool :=
  let K := kmax - 1
  let D := M % 2
  let p := M + D - 1
  let f := K / 2 + 1
  forceN (denom p f) fun den => forceN (2 * den * 5329 ^ K + 1) fun T =>
  forceN (2 * den * 73 ^ K + 1) fun T' => forceN (pk T den p f 0 den) fun B =>
  forceN (pk T' den p f 0 den) fun B' =>
  decide (138 ≤ M ∧ 61 ≤ kmax ∧ kmax < M ∧ 300 * kmax ≤ M ^ 2 ∧ de ≤ 10 ^ 5 ∧ 0 < den ∧
    (10 ^ 5 - de) ^ 2 * 30500 * 4177 * M ≤ 10 ^ 10 * 30443 * 4096 * (M + 2)) &&
  (pkOk den p f 0 den && loop M D den T T' de K 0 B (B / T) B' (B' / T') 0 0 0 0 0 0)

end AutoMath.WeakVarAllK
