module

public import AutoMath.WeakVarAllK.Closed
public import AutoMath.WeakVarAllK.RowCheck

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Soundness of the exact check of one value of `n`
-/

@[expose] public section

open Finset

namespace AutoMath.WeakVarAllK

open AutoMath.WeakVarK2 (WeakVarHolds)

theorem div_le_cast_div_add_one (m : ℕ) {n : ℕ} (hn : 0 < n) :
    (m : ℝ) / n ≤ ((m / n + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hn), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ m hn).le

/-- The integer `eR` is a lower bound for the gain. -/
theorem eR_le {M D den b r : ℕ} {u : ℝ} (hM : 138 ≤ M) (hD : D ≤ 1) (hden : 0 < den) (hr : r ≤ M)
    (hu : 0 ≤ u) (hb : (b : ℝ) = den * (5329 ^ r + 4177 ^ r * u)) :
    (eR M D den b r : ℝ) ≤ 10 ^ 15 * (((M : ℝ) - r) * (1 + 2 / (M : ℝ)) ^ (r + 1) * u -
      (M + 1) * (1 + 1152 / 3025 * D / (M : ℝ) ^ 2) ^ r) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have h1 : den * 5329 ^ r ≤ b := by
    have : ((den * 5329 ^ r : ℕ) : ℝ) ≤ b := by
      rw [hb, mul_add]
      push_cast
      exact le_add_of_nonneg_right (by positivity)
    exact_mod_cast this
  have h2 := growth_le hM (D := D) D.cast_nonneg (by exact_mod_cast hD) r hr
  have h3 := Nat.cast_div_le (α := ℝ) (m := 10 ^ 15 * (M - r) * (M + 2) ^ (r + 1) *
    (b - den * 5329 ^ r)) (n := M ^ (r + 1) * den * 4177 ^ r)
  have h4 := div_le_cast_div_add_one (10 ^ 15 * 2 * r * D) (by omega : 0 < 5 * M)
  have h5 : ((10 ^ 15 * (M - r) * (M + 2) ^ (r + 1) * (b - den * 5329 ^ r) : ℕ) : ℝ) /
      ((M ^ (r + 1) * den * 4177 ^ r : ℕ) : ℝ) =
      10 ^ 15 * ((M - r) * (1 + 2 / (M : ℝ)) ^ (r + 1) * u) := by
    have e1 : (1 : ℝ) + 2 / M = (M + 2) / M := by field_simp
    rw [e1, div_pow]
    push_cast [Nat.cast_sub h1, Nat.cast_sub hr]
    rw [hb]
    field_simp
    ring
  rw [h5] at h3
  have h6 : ((10 ^ 15 * 2 * r * D : ℕ) : ℝ) / ((5 * M : ℕ) : ℝ) =
      10 ^ 15 * (2 / 5 * D * r / M) := by
    push_cast
    field_simp
    ring
  have h7 : ((10 ^ 15 * (M + 1) : ℕ) : ℝ) = 10 ^ 15 * (M + 1) := by
    push_cast
    ring
  rw [h6] at h4
  rw [eR, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_add (10 ^ 15 * (M + 1)), h7]
  linarith

/-- The integer `qR` is an upper bound for the first moment. -/
theorem le_qR {den de b r : ℕ} {u : ℝ} (hden : 0 < den) (hde : de ≤ 10 ^ 5)
    (hb : (b : ℝ) = den * (73 ^ r + 64 ^ r * u)) :
    u ≤ qR den de b r / 10 ^ 15 ∧
      (1 - de / 10 ^ 5 : ℝ) ^ (r + 1) * u ≤ qR den de b r / 10 ^ 15 := by
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have hde' : (de : ℝ) / 10 ^ 5 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    exact_mod_cast hde
  have hde0 : (0 : ℝ) ≤ de / 10 ^ 5 := by positivity
  have hp1 : (1 - de / 10 ^ 5 : ℝ) ^ (r + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hp0 : 0 ≤ (1 - de / 10 ^ 5 : ℝ) ^ (r + 1) := pow_nonneg (by linarith) _
  have hpos : 0 < den * 64 ^ r := by positivity
  rw [qR]
  split_ifs with h
  · have h1 := div_le_cast_div_add_one (10 ^ 15 * (b - den * 73 ^ r)) hpos
    have h2 : ((10 ^ 15 * (b - den * 73 ^ r) : ℕ) : ℝ) / ((den * 64 ^ r : ℕ) : ℝ) =
        10 ^ 15 * u := by
      push_cast [Nat.cast_sub h]
      rw [hb]
      field_simp
      ring
    have h3 : 0 ≤ u := by
      have : ((den * 73 ^ r : ℕ) : ℝ) ≤ b := by exact_mod_cast h
      rw [hb] at this
      push_cast at this
      have h4 : 0 ≤ (den * 64 ^ r : ℝ) * u := by linarith
      exact nonneg_of_mul_nonneg_right h4 (by positivity)
    rw [h2] at h1
    have h4 : u ≤ (((10 ^ 15 * (b - den * 73 ^ r) / (den * 64 ^ r) + 1 : ℕ) : ℤ) : ℝ) /
        10 ^ 15 := by
      rw [le_div_iff₀ (by norm_num), Int.cast_natCast]
      linarith
    exact ⟨h4, (mul_le_of_le_one_left h3 hp1).trans h4⟩
  · have h := (not_le.mp h).le
    set c : ℕ := 10 ^ 5 - (r + 1) * de with hc
    have h1 := Nat.cast_div_le (α := ℝ) (m := 10 ^ 15 * (den * 73 ^ r - b) * c)
      (n := den * 64 ^ r * 10 ^ 5)
    have h2 : ((10 ^ 15 * (den * 73 ^ r - b) * c : ℕ) : ℝ) /
        ((den * 64 ^ r * 10 ^ 5 : ℕ) : ℝ) = 10 ^ 15 * (-u * (c / 10 ^ 5)) := by
      push_cast [Nat.cast_sub h]
      rw [hb]
      field_simp
      ring
    have h3 : u ≤ 0 := by
      have : (b : ℝ) ≤ ((den * 73 ^ r : ℕ) : ℝ) := by exact_mod_cast h
      rw [hb] at this
      push_cast at this
      have h4 : (den * 64 ^ r : ℝ) * u ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right h4 (by positivity)
    have h5 : (c : ℝ) / 10 ^ 5 ≤ (1 - de / 10 ^ 5 : ℝ) ^ (r + 1) := by
      rcases le_total ((r + 1) * de) (10 ^ 5) with h6 | h6
      · have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(de / 10 ^ 5)) (r + 1)
        rw [← sub_eq_add_neg] at this
        refine le_trans (le_of_eq ?_) this
        rw [hc, Nat.cast_sub h6]
        push_cast
        ring
      · rw [hc, Nat.sub_eq_zero_of_le h6, Nat.cast_zero, zero_div]
        exact hp0
    rw [h2] at h1
    have h4 : u * (c / 10 ^ 5) ≤ ((-(((10 ^ 15 * (den * 73 ^ r - b) * c /
        (den * 64 ^ r * 10 ^ 5) : ℕ) : ℤ)) : ℤ) : ℝ) / 10 ^ 15 := by
      rw [le_div_iff₀ (by norm_num), Int.cast_neg, Int.cast_natCast]
      linarith
    have h6 := (mul_le_mul_of_nonpos_left h5 h3).trans h4
    rw [mul_comm] at h6
    exact ⟨(le_mul_of_le_one_left h3 hp1).trans h6, h6⟩

/-- A successful check proves the failure of the inequality. -/
theorem row_sound {M de kmax k d : ℕ} (h : rowOk M de kmax = true) (hk : 61 ≤ k) (hk' : k ≤ kmax)
    (hd : 3 ≤ d) : ¬ WeakVarHolds (M + 2) k d := by
  simp only [rowOk, forceN_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, -, h3, h4, h5, h6, h7⟩, hok, hl⟩ := h
  have hD1 : M % 2 ≤ 1 := by omega
  have hDs : ∑ b : Fin M, sg b = ((M % 2 : ℕ) : ℝ) := by
    rw [sum_sg]
    split_ifs with he
    · rw [Nat.even_iff.mp he, Nat.cast_zero]
    · rw [Nat.odd_iff.mp (Nat.not_even_iff_odd.mp he), Nat.cast_one]
  have : NeZero M := ⟨by omega⟩
  generalize M % 2 = D at *
  generalize denom (M + D - 1) ((kmax - 1) / 2 + 1) = den at *
  have hU := fun r (hr : r < kmax - 1) => tb_sound (x := 4177) (y := 1152) (γ := 4177)
    sg_cases (Fintype.card_fin M) hDs hD1 (by norm_num) (by norm_num) (by omega : kmax - 1 < M)
    (Nat.lt_add_one (2 * den * 5329 ^ (kmax - 1))) hok hr
  have hQ := fun r (hr : r < kmax - 1) => tb_sound (x := 9) (y := 64) (γ := 64)
    sg_cases (Fintype.card_fin M) hDs hD1 (by norm_num) (by norm_num) (by omega : kmax - 1 < M)
    (Nat.lt_add_one (2 * den * 73 ^ (kmax - 1))) hok hr
  norm_num only at hU hQ hl
  generalize 2 * den * 5329 ^ (kmax - 1) + 1 = T at *
  generalize 2 * den * 73 ^ (kmax - 1) + 1 = T' at *
  generalize pk T den (M + D - 1) ((kmax - 1) / 2 + 1) 0 den = B at *
  generalize pk T' den (M + D - 1) ((kmax - 1) / 2 + 1) 0 den = B' at *
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℤ, ∀ r, E r =
    eR M D den ((tb T 4177 1152 B (B / T) r).1 % T) r := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q : ℕ → ℤ, ∀ r, Q r =
    qR den de ((tb T' 9 64 B' (B' / T') r).1 % T') r := ⟨_, fun _ => rfl⟩
  have hL := loop_sound E Q hE hQ' (kmax - 1) 0 (by simpa only [tb, range_zero, sum_empty] using hl)
  simp only [Nat.zero_add] at hL
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have hE1 : ∀ r < K, (E r : ℝ) ≤ 10 ^ 15 * (((M : ℝ) - r) * (1 + 2 / (M : ℝ)) ^ (r + 1) *
      avg M (pth (sg (M := M)) 1 (1152 / 4177) r) -
        (M + 1) * (1 + 1152 / 3025 * D / (M : ℝ) ^ 2) ^ r) := by
    intro r hr
    rw [hE]
    exact eR_le h1 hD1 h6 (by omega) (mul_nonneg (by positivity) (sum_nonneg fun e _ =>
      pth_nonneg sg_cases (by norm_num) (by norm_num) r _)) (hU r (by omega))
  have hQ1 : ∀ r < K, avg M (pth (sg (M := M)) (9 / 64) 1 r) ≤ Q r / 10 ^ 15 ∧
      (1 - de / 10 ^ 5 : ℝ) ^ (r + 1) * avg M (pth (sg (M := M)) (9 / 64) 1 r) ≤
        Q r / 10 ^ 15 := by
    intro r hr
    rw [hQ']
    exact le_qR h6 h5 (hQ r (by omega))
  have hE0 : ∀ r < K, (0 : ℝ) ≤ E r := fun r hr => by exact_mod_cast (hL r (by omega)).1
  have hfin := (hL (K - 1) (by omega)).2 (by omega)
  rw [show K - 1 + 2 = K + 1 by omega, show K - 1 + 1 = K by omega] at hfin
  clear hL hU hQ hl hok hE hQ'
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hK : (60 : ℝ) ≤ K := by exact_mod_cast (by omega : 60 ≤ K)
  have hx0 : (0 : ℝ) ≤ 57 / (500 * ((K : ℝ) + 1)) := by positivity
  have hx1 : (57 : ℝ) / (500 * ((K : ℝ) + 1)) ≤ 57 / 30500 := by
    gcongr
    linarith
  refine not_holds_of_gain hd h1 (by omega) (le_trans (by omega) h4) (hl := (1 - de / 10 ^ 5 : ℝ))
    ?_ ?_ (q := fun r => Q r / 10 ^ 15) hQ1 ?_
  · rw [sub_nonneg, div_le_one (by norm_num)]
    exact_mod_cast h5
  · have h8 : ((10 : ℝ) ^ 5 - de) ^ 2 * 30500 * 4177 * M ≤
        10 ^ 10 * 30443 * 4096 * (M + 2) := by
      have := (Nat.cast_le (α := ℝ)).mpr h7
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h5] at this
      push_cast at this
      linarith
    calc (1 - de / 10 ^ 5 : ℝ) ^ 2 =
          (((10 : ℝ) ^ 5 - de) ^ 2 * 30500 * 4177 * (M : ℝ)) /
            (10 ^ 10 * 30500 * 4177 * (M : ℝ)) := by
          field_simp
      _ ≤ (10 ^ 10 * 30443 * 4096 * ((M : ℝ) + 2)) / (10 ^ 10 * 30500 * 4177 * (M : ℝ)) := by gcongr
      _ = (1 - 57 / 30500) * (1 + 2 / (M : ℝ)) * (4096 / 4177) := by
          field_simp
          ring
      _ ≤ _ := by gcongr
  · have h9 : ∑ r ∈ range K, (E r : ℝ) * (1 - (r + 1) * (57 / (500 * ((K : ℝ) + 1))) +
        (r + 1) * r / 2 * (57 / (500 * ((K : ℝ) + 1))) ^ 2 -
          (r + 1) * r * (r - 1) / 6 * (57 / (500 * ((K : ℝ) + 1))) ^ 3) ≤
        10 ^ 15 * ∑ r ∈ range K, (1 - 57 / (500 * ((K : ℝ) + 1))) ^ (r + 1) *
          (((M : ℝ) - r) * (1 + 2 / (M : ℝ)) ^ (r + 1) *
            avg M (pth (sg (M := M)) 1 (1152 / 4177) r) -
              (M + 1) * (1 + 1152 / 3025 * (∑ b : Fin M, sg b) / (M : ℝ) ^ 2) ^ r) := by
      rw [mul_sum, hDs]
      refine sum_le_sum fun r hr => ?_
      have hr := mem_range.mp hr
      have h := cubic_le_pow hx0 (hx1.trans (by norm_num)) (r + 1)
      push_cast at h
      rw [add_sub_cancel_right, show (r : ℝ) + 1 - 2 = r - 1 by ring] at h
      have hp : 0 ≤ (1 - 57 / (500 * ((K : ℝ) + 1))) ^ (r + 1) := pow_nonneg (by linarith) _
      calc _ ≤ (E r : ℝ) * (1 - 57 / (500 * ((K : ℝ) + 1))) ^ (r + 1) :=
            mul_le_mul_of_nonneg_left h (hE0 r hr)
        _ ≤ _ := mul_le_mul_of_nonneg_right (hE1 r hr) hp
        _ = _ := by ring
    rw [finOk, decide_eq_true_eq] at hfin
    have hfin := (Int.cast_lt (R := ℝ)).mpr hfin
    push_cast at hfin
    rw [add_sub_cancel_right] at hfin
    have e1 : ∑ r ∈ range K, (E r : ℝ) * (1 - (r + 1) * (57 / (500 * ((K : ℝ) + 1))) +
        (r + 1) * r / 2 * (57 / (500 * ((K : ℝ) + 1))) ^ 2 -
          (r + 1) * r * (r - 1) / 6 * (57 / (500 * ((K : ℝ) + 1))) ^ 3) =
        ∑ r ∈ range K, (E r : ℝ) -
          57 / (500 * ((K : ℝ) + 1)) * ∑ r ∈ range K, ((r : ℝ) + 1) * E r +
          (57 / (500 * ((K : ℝ) + 1))) ^ 2 / 2 * ∑ r ∈ range K, ((r : ℝ) + 1) * r * E r -
          (57 / (500 * ((K : ℝ) + 1))) ^ 3 / 6 *
            ∑ r ∈ range K, ((r : ℝ) + 1) * r * (r - 1) * E r := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun r _ => by ring
    have e2 : ∑ r ∈ range K, ((K : ℝ) - 1 - r) * (9 / 64 * (Q r / 10 ^ 15)) =
        9 / 64 / 10 ^ 15 * ∑ r ∈ range K, ((K : ℝ) - 1 - r) * Q r := by
      rw [mul_sum]
      exact sum_congr rfl fun r _ => by ring
    rw [e1] at h9
    rw [e2]
    generalize ∑ r ∈ range K, (E r : ℝ) = s₀ at *
    generalize ∑ r ∈ range K, ((r : ℝ) + 1) * E r = s₁ at *
    generalize ∑ r ∈ range K, ((r : ℝ) + 1) * r * E r = s₂ at *
    generalize ∑ r ∈ range K, ((r : ℝ) + 1) * r * (r - 1) * E r = s₃ at *
    generalize ∑ r ∈ range K, ((K : ℝ) - 1 - r) * Q r = q₁ at *
    have h10 : 2 * (K : ℝ) + 2 * (9 / 64 / 10 ^ 15 * q₁) < 657 / 4177 * ((s₀ -
        57 / (500 * ((K : ℝ) + 1)) * s₁ + (57 / (500 * ((K : ℝ) + 1))) ^ 2 / 2 * s₂ -
          (57 / (500 * ((K : ℝ) + 1))) ^ 3 / 6 * s₃) / 10 ^ 15) := by
      have hX : (0 : ℝ) < 6 * 32 * 4177 * (500 * ((K : ℝ) + 1)) ^ 3 * 10 ^ 15 := by positivity
      refine lt_of_mul_lt_mul_right ?_ hX.le
      refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hfin ?_)
      · ring
      · field_simp
        ring
    refine h10.trans_le ?_
    gcongr
    rw [div_le_iff₀ (by norm_num)]
    linarith

end AutoMath.WeakVarAllK
