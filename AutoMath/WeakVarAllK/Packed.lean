module

public import AutoMath.WeakVarAllK.SignTable
public import Mathlib.Tactic.FieldSimp

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The averages of the path products in packed integer arithmetic

The recursion for `tabA` and `tabC` has the same coefficients for every `j`. After the shift
`den (ω ^ m + γ ^ m tabA)` all entries are natural numbers below a bound `T`, so a whole row is
stored as the digits of one number in base `T`, and one step of the recursion is a linear
combination of two numbers and one division by `T`.
-/

@[expose] public section

open Finset

namespace AutoMath.WeakVarAllK

/-- The last `l` digits of `B` in base `T` are `b 0, …, b (l - 1)`, up to carries. -/
def Dig (T : ℕ) : ℕ → ℕ → (ℕ → ℕ) → Prop
  | 0, _, _ => True
  | l + 1, B, b => ∃ R, B = b 0 + T * R ∧ Dig T l R fun j => b (j + 1)

theorem Dig.mono {T l l' B : ℕ} {b : ℕ → ℕ} (h : l' ≤ l) (hB : Dig T l B b) : Dig T l' B b := by
  induction l' generalizing l B b with
  | zero => trivial
  | succ l' ih =>
    obtain ⟨l, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    obtain ⟨R, h1, h2⟩ := hB
    exact ⟨R, h1, ih (by omega) h2⟩

theorem Dig.comb {T l B C : ℕ} {b c : ℕ → ℕ} (x y : ℕ) (hB : Dig T l B b) (hC : Dig T l C c) :
    Dig T l (x * B + y * C) fun j => x * b j + y * c j := by
  induction l generalizing B C b c with
  | zero => trivial
  | succ l ih =>
    obtain ⟨R, rfl, h2⟩ := hB
    obtain ⟨R', rfl, h3⟩ := hC
    exact ⟨x * R + y * R', by ring, ih h2 h3⟩

theorem Dig.head {T l B : ℕ} {b : ℕ → ℕ} (hB : Dig T (l + 1) B b) (h : b 0 < T) :
    B % T = b 0 ∧ Dig T l (B / T) fun j => b (j + 1) := by
  obtain ⟨R, rfl, h2⟩ := hB
  refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h], ?_⟩
  rwa [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

/-- The packed recursion. -/
def tb (T x y B C : ℕ) : ℕ → ℕ × ℕ
  | 0 => (B, C)
  | r + 1 => (x * (tb T x y B C r).1 + y * (tb T x y B C r).2,
      x * ((tb T x y B C r).1 / T) + y * (tb T x y B C r).2)

/-- The packed starting values, where `x / den` is the absolute value of `E_{2 j}`. -/
def pk (T den p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, j, x => (if j % 2 = 0 then den + x else den - x) +
      T * pk T den p f (j + 1) (x * (2 * j + 1) / (p - 2 * j))

/-- The divisions in `pk` are exact. -/
def pkOk (den p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, j, x => decide (x ≤ den) && (decide (x * (2 * j + 1) % (p - 2 * j) = 0) &&
      pkOk den p f (j + 1) (x * (2 * j + 1) / (p - 2 * j)))

variable {β : Type*} [Fintype β] [DecidableEq β] {σ : β → ℝ} {M : ℕ} [NeZero M]

theorem pk_sound (hσ : ∀ b, σ b = 1 ∨ σ b = -1) (hM : Fintype.card β = M) {D : ℕ}
    (hD : ∑ b, σ b = D) (hD1 : D ≤ 1) (T den : ℕ) (f : ℕ) :
    ∀ j x : ℕ, 2 * (j + f) < M + 2 → pkOk den (M + D - 1) f j x = true →
      (x : ℝ) * (-1) ^ j = den * El σ M (2 * j) →
      ∃ v : ℕ → ℕ, Dig T f (pk T den (M + D - 1) f j x) v ∧
        ∀ i < f, (v i : ℝ) = den * (1 + El σ M (2 * (j + i))) ∧ v i ≤ 2 * den := by
  induction f with
  | zero => exact fun j x _ _ _ => ⟨fun _ => 0, trivial, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ f ih =>
    intro j x hj hok hx
    rw [pkOk] at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨h1, h2, h3⟩ := hok
    set v₀ := if j % 2 = 0 then den + x else den - x with hv₀
    have hv : (v₀ : ℝ) = den * (1 + El σ M (2 * j)) ∧ v₀ ≤ 2 * den := by
      rw [mul_add, ← hx, mul_one, hv₀]
      split_ifs with h
      · rw [(Nat.even_iff.mpr h).neg_one_pow]
        push_cast
        exact ⟨by ring, by omega⟩
      · rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow]
        push_cast [Nat.cast_sub h1]
        exact ⟨by ring, by omega⟩
    rcases f with _ | f
    · refine ⟨fun _ => v₀, ⟨_, rfl, trivial⟩, fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      exact hv
    · have hj' : 2 * j + 1 < M := by omega
      have e := El_even hσ hM hD hD1 j hj'
      have hp : ((M + D - 1 - 2 * j : ℕ) : ℝ) = (M : ℝ) + D - 1 - 2 * j := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      have hp0 : (0 : ℝ) < ((M + D - 1 - 2 * j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < M + D - 1 - 2 * j)
      have hx' : ((x * (2 * j + 1) / (M + D - 1 - 2 * j) : ℕ) : ℝ) *
          (M + D - 1 - 2 * j : ℕ) = x * (2 * j + 1) := by
        exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)
      obtain ⟨v, hv1, hv2⟩ := ih (j + 1) _ (by omega) h3 (by
        refine mul_right_cancel₀ hp0.ne' ?_
        rw [← hp] at e
        rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_succ]
        linear_combination (-(-1) ^ j) * hx' - (2 * j + 1) * hx - den * e)
      refine ⟨fun i => i.casesOn v₀ v, ⟨_, rfl, hv1⟩, fun i hi => ?_⟩
      rcases i with _ | i
      · exact hv
      · have := hv2 i (by omega)
        rwa [Nat.add_right_comm, Nat.add_assoc] at this

/-- The last digit of the packed row is the shifted average of `pth`. -/
theorem tb_sound (hσ : ∀ b, σ b = 1 ∨ σ b = -1) (hM : Fintype.card β = M) {D : ℕ}
    (hD : ∑ b, σ b = D) (hD1 : D ≤ 1) {T den x y γ K : ℕ} (hγ : 0 < γ) (hxy : 0 < x + y)
    (hKM : K < M) (hT : 2 * den * (x + y) ^ K < T)
    (hok : pkOk den (M + D - 1) (K / 2 + 1) 0 den = true)
    {r : ℕ} (hr : r < K) :
    (((tb T x y (pk T den (M + D - 1) (K / 2 + 1) 0 den)
      (pk T den (M + D - 1) (K / 2 + 1) 0 den / T) r).1 % T : ℕ) : ℝ) =
        den * (((x + y : ℕ) : ℝ) ^ r + (γ : ℝ) ^ r * avg M (pth σ (x / γ) (y / γ) r)) := by
  have hT' : ∀ m ≤ K, 2 * den * (x + y) ^ m < T := by
    intro m hm
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hxy hm)).trans_lt hT
  set B₀ := pk T den (M + D - 1) (K / 2 + 1) 0 den with hB₀
  have key : ∀ m e : ℕ, m + e = K → ∃ b c : ℕ → ℕ,
      Dig T ((e + 1) / 2) (tb T x y B₀ (B₀ / T) m).1 b ∧
      Dig T (e / 2) (tb T x y B₀ (B₀ / T) m).2 c ∧
      (∀ j, 2 * j < e → (b j : ℝ) = den * (((x + y : ℕ) : ℝ) ^ m +
        (γ : ℝ) ^ m * tabA σ M (x / γ) (y / γ) m j) ∧ b j ≤ 2 * den * (x + y) ^ m) ∧
      ∀ j, 2 * j + 1 < e → (c j : ℝ) = den * (((x + y : ℕ) : ℝ) ^ m +
        (γ : ℝ) ^ m * tabC σ M (x / γ) (y / γ) m j) ∧ c j ≤ 2 * den * (x + y) ^ m := by
    intro m
    induction m with
    | zero =>
      intro e he
      obtain rfl : e = K := by omega
      obtain ⟨v, h1, h2⟩ := pk_sound hσ hM hD hD1 T den (e / 2 + 1) 0 den (by omega) hok
        (by simp [El_zero hM])
      have h3 := h1.head (by
        have := (h2 0 (by omega)).2
        have := hT' 0 (Nat.zero_le _)
        rw [pow_zero, Nat.mul_one] at this
        omega)
      refine ⟨v, fun j => v (j + 1), h1.mono (by omega), h3.2, fun j hj => ?_, fun j hj => ?_⟩
      · have := h2 j (by omega)
        rw [tabA_zero_left, pow_zero, pow_zero, one_mul, pow_zero, Nat.mul_one]
        rwa [Nat.zero_add] at this
      · have := h2 (j + 1) (by omega)
        rw [tabC_zero_left, pow_zero, pow_zero, one_mul, pow_zero, Nat.mul_one]
        rwa [Nat.zero_add] at this
    | succ m ih =>
      intro e he
      obtain ⟨b, c, h1, h2, h3, h4⟩ := ih (e + 1) (by omega)
      have hγ' : (γ : ℝ) ≠ 0 := by exact_mod_cast hγ.ne'
      have h5 : Dig T (e / 2 + 1) (tb T x y B₀ (B₀ / T) m).1 b := h1.mono (by omega)
      have h6 := h5.head ((h3 0 (by omega)).2.trans_lt (hT' m (by omega)))
      refine ⟨fun j => x * b j + y * c j, fun j => x * b (j + 1) + y * c j,
        (h1.mono (by omega)).comb x y h2, h6.2.comb x y (h2.mono (by omega)), fun j hj => ?_,
        fun j hj => ?_⟩
      · obtain ⟨h7, h8⟩ := h3 j (by omega)
        obtain ⟨h9, h10⟩ := h4 j (by omega)
        constructor
        · rw [tabA_succ _ _ (by omega)]
          push_cast at h7 h9 ⊢
          rw [h7, h9, pow_succ, pow_succ]
          field_simp
          ring
        · calc x * b j + y * c j ≤ x * (2 * den * (x + y) ^ m) + y * (2 * den * (x + y) ^ m) := by
                gcongr
            _ = _ := by ring
      · obtain ⟨h7, h8⟩ := h3 (j + 1) (by omega)
        obtain ⟨h9, h10⟩ := h4 j (by omega)
        constructor
        · rw [tabC_succ hσ _ _ (by omega)]
          push_cast at h7 h9 ⊢
          rw [h7, h9, pow_succ, pow_succ]
          field_simp
          ring
        · calc x * b (j + 1) + y * c j ≤
                x * (2 * den * (x + y) ^ m) + y * (2 * den * (x + y) ^ m) := by gcongr
            _ = _ := by ring
  obtain ⟨b, c, h1, -, h3, -⟩ := key r (K - r) (by omega)
  have h4 := h3 0 (by omega)
  have h5 : Dig T (0 + 1) (tb T x y B₀ (B₀ / T) r).1 b := h1.mono (by omega)
  rw [(h5.head (h4.2.trans_lt (hT' r hr.le))).1, h4.1, tabA_zero_right]

end AutoMath.WeakVarAllK
