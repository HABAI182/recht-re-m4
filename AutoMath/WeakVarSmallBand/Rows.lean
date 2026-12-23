module

public import AutoMath.WeakVarSmallBand.Invariant

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The rows `7 ≤ n ≤ 220`

After multiplication by powers of `2 (n - 1)` the recursion `state` runs in `ℤ[√2]`. Elements
`a + b √2` are stored as pairs of integers, and their signs are decided by comparing squares.
-/

@[expose] public section

namespace AutoMath.WeakVarSmallBand

/-- A sufficient condition for `0 < a + b √2`. -/
def posZ (a b : ℤ) : Bool :=
  (decide (0 < a) && decide (2 * (b * b) < a * a)) ||
    (decide (0 < b) && decide (a * a < 2 * (b * b)))

theorem posZ_sound {a b : ℤ} (h : posZ a b = true) : 0 < (a : ℝ) + b * √2 := by
  have h2 := sq_sqrt_two
  have h3 : 0 < √2 := by positivity
  simp only [posZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have h0' : (0 : ℝ) < a := by exact_mod_cast h0
    have h1' : 2 * ((b : ℝ) * b) < a * a := by exact_mod_cast h1
    have : |(b : ℝ) * √2| < a := abs_lt_of_sq_lt_sq (by nlinarith) h0'.le
    linarith [(abs_lt.mp this).1]
  · have h0' : (0 : ℝ) < b := by exact_mod_cast h0
    have h1' : (a : ℝ) * a < 2 * (b * b) := by exact_mod_cast h1
    have : |(a : ℝ)| < b * √2 := abs_lt_of_sq_lt_sq (by nlinarith) (by positivity)
    linarith [(abs_lt.mp this).1]

/-- The value `f x`. The case distinction makes the kernel evaluate `x` first. -/
def force (x : ℤ) (f : ℤ → Bool) : Bool :=
  match x with
  | .ofNat 0 => f 0
  | .ofNat (m + 1) => f (.ofNat (m + 1))
  | .negSucc 0 => f (.negSucc 0)
  | .negSucc (m + 1) => f (.negSucc (m + 1))

theorem force_eq (x : ℤ) (f : ℤ → Bool) : force x f = f x := by
  rcases x with (_ | _) | (_ | _) <;> rfl

/-- The integers `(u₁, u₂, v₁, v₂)` with `α = (u₁ + u₂ √2) / s`, `C = (v₁ + v₂ √2) / s` and
`s = (√2 p) ^ j` are followed for `fuel` steps, and `f` is applied to the result. -/
def iter (p : ℤ) : (fuel : ℕ) → (u₁ u₂ v₁ v₂ : ℤ) → (ℤ → ℤ → ℤ → ℤ → Bool) → Bool
  | 0, u₁, u₂, v₁, v₂, f => f u₁ u₂ v₁ v₂
  | fuel + 1, u₁, u₂, v₁, v₂, f =>
      force (p * u₁ - v₁) fun a₁ => force (p * u₂ - v₂) fun a₂ =>
      force (2 * (p + 1) * v₂ + a₁) fun c₁ => force ((p + 1) * v₁ + a₂) fun c₂ =>
      iter p fuel a₁ a₂ c₁ c₂ f

theorem iter_sound {p : ℤ} (hp : 0 < p) (f : ℤ → ℤ → ℤ → ℤ → Bool) (fuel : ℕ) :
    ∀ (j : ℕ) (u₁ u₂ v₁ v₂ : ℤ), iter p fuel u₁ u₂ v₁ v₂ f = true →
      (state (1 / p) j).1 * (√2 * p) ^ j = u₁ + u₂ * √2 →
      (state (1 / p) j).2.1 * (√2 * p) ^ j = v₁ + v₂ * √2 →
      ∃ a₁ a₂ c₁ c₂ : ℤ, f a₁ a₂ c₁ c₂ = true ∧
        (state (1 / p) (j + fuel)).1 * (√2 * p) ^ (j + fuel) = a₁ + a₂ * √2 ∧
        (state (1 / p) (j + fuel)).2.1 * (√2 * p) ^ (j + fuel) = c₁ + c₂ * √2 := by
  induction fuel with
  | zero => exact fun j u₁ u₂ v₁ v₂ h hu hv => ⟨u₁, u₂, v₁, v₂, h, hu, hv⟩
  | succ fuel ih =>
    intro j u₁ u₂ v₁ v₂ h hu hv
    simp only [iter, force_eq] at h
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have h2 := sq_sqrt_two
    have h3 : 0 < √2 := by positivity
    have hu' : (state (1 / p) (j + 1)).1 * (√2 * p) ^ (j + 1) =
        ((p * u₁ - v₁ : ℤ) : ℝ) + ((p * u₂ - v₂ : ℤ) : ℝ) * √2 := by
      have : (state (1 / p) (j + 1)).1 * (√2 * p) ^ (j + 1) =
          p * ((state (1 / p) j).1 * (√2 * p) ^ j) -
            (state (1 / p) j).2.1 * (√2 * p) ^ j := by
        rw [pow_succ]
        generalize (√2 * (p : ℝ)) ^ j = s
        simp only [state]
        field_simp
      rw [this, hu, hv]
      push_cast
      ring
    have hv' : (state (1 / p) (j + 1)).2.1 * (√2 * p) ^ (j + 1) =
        ((2 * (p + 1) * v₂ + (p * u₁ - v₁) : ℤ) : ℝ) +
          (((p + 1) * v₁ + (p * u₂ - v₂) : ℤ) : ℝ) * √2 := by
      have : (state (1 / p) (j + 1)).2.1 * (√2 * p) ^ (j + 1) =
          √2 * (p + 1) * ((state (1 / p) j).2.1 * (√2 * p) ^ j) +
            (state (1 / p) (j + 1)).1 * (√2 * p) ^ (j + 1) := by
        rw [pow_succ]
        generalize (√2 * (p : ℝ)) ^ j = s
        simp only [state]
        field_simp
        ring
      rw [this, hu', hv]
      push_cast
      linear_combination ((p : ℝ) + 1) * v₂ * h2
    have h4 := ih (j + 1) _ _ _ _ h hu' hv'
    rwa [Nat.add_right_comm, Nat.add_assoc] at h4

/-- The inequality `q(α, C) < q(1, 0)`, multiplied by `p s²`, where `S = s²`. -/
def qOk (p S u₁ u₂ v₁ v₂ : ℤ) : Bool :=
  posZ
    ((3 * p + 1) * (S - (u₁ * u₁ + 2 * (u₂ * u₂))) - 2 * p * (2 * (u₁ * u₂)) -
      2 * (p + 1) * (u₁ * v₁ + 2 * (u₂ * v₂)) -
      ((p - 1) * (v₁ * v₁ + 2 * (v₂ * v₂)) + 2 * p * (2 * (v₁ * v₂))))
    (p * (S - (u₁ * u₁ + 2 * (u₂ * u₂))) - (3 * p + 1) * (2 * (u₁ * u₂)) -
      2 * (p + 1) * (u₁ * v₂ + u₂ * v₁) -
      ((p - 1) * (2 * (v₁ * v₂)) + p * (v₁ * v₁ + 2 * (v₂ * v₂))))

theorem qOk_sound {p : ℤ} (hp : 0 < p) {S u₁ u₂ v₁ v₂ : ℤ} {s a c : ℝ} (hs : 0 < s)
    (hS : s ^ 2 = S) (hu : a * s = u₁ + u₂ * √2) (hv : c * s = v₁ + v₂ * √2)
    (h : qOk p S u₁ u₂ v₁ v₂ = true) : q (1 / p) a c < q (1 / p) 1 0 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 := sq_sqrt_two
  have h3 := posZ_sound h
  push_cast at h3
  have h4 : 0 < (q (1 / p) 1 0 - q (1 / p) a c) * (p * s ^ 2) := by
    have : (q (1 / p) 1 0 - q (1 / p) a c) * (p * s ^ 2) =
        (1 + √2 * p + 3 * p) * (s ^ 2 - (a * s) ^ 2) - 2 * (p + 1) * (a * s) * (c * s) -
          (√2 * p + p - 1) * (c * s) ^ 2 := by
      simp only [q]
      field_simp
      ring
    rw [this, hS, hu, hv]
    refine lt_of_lt_of_eq h3 ?_
    generalize √2 = w at *
    linear_combination (2*p*u₁*u₂ + 3*p*u₂ ^ 2 + 2*p*u₂*v₂ + 2*p*v₁*v₂ + p*v₂ ^ 2 + u₂ ^ 2 +
      2*u₂*v₂ - v₂ ^ 2 + w*(p*u₂ ^ 2 + p*v₂ ^ 2)) * h2
  linarith [(mul_pos_iff_of_pos_right (by positivity)).mp h4]

/-- The check for one pair `(n, k)` with `n = p + 1`. With `mono` set it also checks
`α < 0 < C + 5 α`. -/
def pairOk (p k : ℕ) (mono : Bool) : Bool :=
  iter p k 1 0 0 0 fun u₁ u₂ v₁ v₂ =>
    qOk p (((2 * (p * p)) ^ k : ℕ) : ℤ) u₁ u₂ v₁ v₂ &&
      (!mono || (posZ (-u₁) (-u₂) && posZ (v₁ + 5 * u₁) (v₂ + 5 * u₂)))

theorem pairOk_sound {p k : ℕ} (hp : 3 ≤ p) {mono : Bool} (h : pairOk p k mono = true) :
    1 < (state (1 / p) k).2.2 ∧ (mono = true →
      (state (1 / p) k).1 ≤ 0 ∧ 0 ≤ (state (1 / p) k).2.1 + 5 * (state (1 / p) k).1) := by
  have hp0 : (0 : ℤ) < p := by omega
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨u₁, u₂, v₁, v₂, h1, hu, hv⟩ := iter_sound hp0 _ k 0 1 0 0 0 h (by simp [state])
    (by simp [state])
  simp only [Int.cast_natCast, Nat.zero_add] at hu hv
  have hs : 0 < (√2 * (p : ℝ)) ^ k := by positivity
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1
  constructor
  · refine one_lt_of_q_lt (by positivity) (one_div_le_one_div_of_le (by norm_num) hp') ?_
    have := qOk_sound hp0 hs (S := (((2 * (p * p)) ^ k : ℕ) : ℤ)) ?_ hu hv h1.1
    · simpa using this
    · push_cast
      rw [← pow_mul, mul_comm k 2, pow_mul, mul_pow, sq_sqrt_two]
      ring
  · intro hm
    obtain ⟨h2, h3⟩ := h1.2.resolve_left (by simp [hm])
    have h2' := posZ_sound h2
    have h3' := posZ_sound h3
    push_cast at h2' h3'
    constructor
    · have : 0 < -(state (1 / p) k).1 * (√2 * (p : ℝ)) ^ k := by
        rw [neg_mul, hu]
        linarith
      linarith [(mul_pos_iff_of_pos_right hs).mp this]
    · have : 0 < ((state (1 / p) k).2.1 + 5 * (state (1 / p) k).1) * (√2 * (p : ℝ)) ^ k := by
        rw [add_mul, mul_assoc, hu, hv]
        linarith
      exact ((mul_pos_iff_of_pos_right hs).mp this).le

/-- Once `α ≤ 0 ≤ C + 5 α`, the value `N` does not decrease any more. -/
theorem mono_from {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 22) {j : ℕ} (ha : (state ρ j).1 ≤ 0)
    (hc : 0 ≤ (state ρ j).2.1 + 5 * (state ρ j).1) (i : ℕ) :
    (state ρ (j + i)).1 ≤ 0 ∧ 0 ≤ (state ρ (j + i)).2.1 + 5 * (state ρ (j + i)).1 ∧
      (state ρ j).2.2 ≤ (state ρ (j + i)).2.2 := by
  induction i with
  | zero => exact ⟨ha, hc, le_rfl⟩
  | succ i ih =>
    obtain ⟨h2, h3, h4⟩ := ih
    have hw : √2 < (1.4143 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hw0 : 0 < √2 := by positivity
    rw [← Nat.add_assoc]
    simp only [state, div_sqrt_two]
    generalize (state ρ (j + i)).1 = a at *
    generalize (state ρ (j + i)).2.1 = c at *
    have hc0 : 0 ≤ c := by linarith
    have hρc : 0 ≤ ρ * c := mul_nonneg h0 hc0
    have hρc' : ρ * c ≤ 1 / 22 * c := mul_le_mul_of_nonneg_right h1 hc0
    have h5 : √2 / 2 * (ρ * c - a) ≤ 1.4143 / 2 * (ρ * c - a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h6 : 0 ≤ √2 / 2 * (ρ * c - a) := mul_nonneg (by linarith) (by linarith)
    have h7 : 0 ≤ ρ * (-a * c) := mul_nonneg h0 (mul_nonneg (by linarith) hc0)
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The smallest `k` that is needed for `n` matrices. -/
def kmin (n : ℕ) : ℕ :=
  if n < 33 then (n + 8) / 2
  else if n < 125 then min ((n + 8) / 2) ((5 * n + 121) / 12)
  else min ((5 * n + 121) / 12) (max 61 ((9 * n + 105) / 22))

/-- The check for one row: all `k` if `n ≤ 22`, and `k = kmin n` with the monotonicity condition
otherwise. -/
def rowOk (n : ℕ) : Bool :=
  if n < 23 then (List.range (n + 1 - kmin n)).all fun i => pairOk (n - 1) (kmin n + i) false
  else pairOk (n - 1) (kmin n) true

theorem rows_ok : ((List.range 214).all fun i => rowOk (i + 7)) = true := by
  decide +kernel

theorem rows {n k : ℕ} (hn : 7 ≤ n) (hn' : n ≤ 220) (hk : kmin n ≤ k) (hkn : k ≤ n) :
    1 < (state (1 / ((n : ℝ) - 1)) k).2.2 := by
  have h := List.all_eq_true.mp rows_ok (n - 7) (List.mem_range.mpr (by omega))
  have e : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [Nat.sub_add_cancel hn, rowOk] at h
  rw [← e]
  split_ifs at h with h23
  · have h1 := List.all_eq_true.mp h (k - kmin n) (List.mem_range.mpr (by omega))
    rw [Nat.add_sub_cancel' hk] at h1
    exact (pairOk_sound (by omega) h1).1
  · obtain ⟨h1, h2⟩ := pairOk_sound (by omega) h
    obtain ⟨h3, h4⟩ := h2 rfl
    have hp : (22 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (by omega : 22 ≤ n - 1)
    have h5 := mono_from (by positivity) (one_div_le_one_div_of_le (by norm_num) hp) h3 h4
      (k - kmin n)
    rw [Nat.add_sub_cancel' hk] at h5
    exact h1.trans_le h5.2.2

end AutoMath.WeakVarSmallBand
