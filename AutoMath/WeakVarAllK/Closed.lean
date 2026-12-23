module

public import AutoMath.WeakVarAllK.TwoSign

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# A closed lower bound for the gain of the two-sign family

Let `u m = avg (pth 1 κ m)`. The numbers `(M - m) (1 + 2 / M) ^ (m + 1) u m` start at `M + 2`. By
`pth_step` they satisfy a recursive inequality with the subsolution
`M + 2 + (3 / 5) m - (9 / 20) m² / M - (13 / 10) m³ / M²` for `m ≤ (23 / 50) M`. With Bernoulli's
inequality for the powers of `1 - 57 / (500 k)` this reduces the criterion `not_holds_of_gain` to
one inequality between explicit numbers. The bound is monotone in `M`, so `M` may be replaced by a
smaller real number `M₀`.
-/

@[expose] public section

open Finset

namespace AutoMath.WeakVarAllK

open AutoMath.WeakVarK2 (WeakVarHolds)

/-- The quartic form in the leading part of the step inequality. -/
theorem quartic_nonneg {s M : ℝ} (hs : 0 ≤ s) (h : 50 * s ≤ 23 * M) :
    0 ≤ 13 / 5 * s ^ 4 - 793223 / 208850 * M * s ^ 3 + 578167 / 384284 * M ^ 2 * s ^ 2 -
      14693843 / 99433485 * M ^ 3 * s + 50661 / 8838532 * M ^ 4 := by
  rcases le_total (16 * s) M with h1 | h1
  · obtain ⟨w, hw, rfl⟩ : ∃ w, 0 ≤ w ∧ M = 16 * s + w := ⟨M - 16 * s, by linarith, by ring⟩
    refine le_of_le_of_eq (b := 48396073841 / 497167425 * s ^ 4 +
      8208444619 / 331444950 * s ^ 3 * w +
      426291103 / 132577980 * s ^ 2 * w ^ 2 + 21782077 / 99433485 * s * w ^ 3 +
      50661 / 8838532 * w ^ 4) (by positivity) (by ring)
  · obtain ⟨v, w, hv, hw, rfl, rfl⟩ : ∃ v w : ℝ, 0 ≤ v ∧ 0 ≤ w ∧ M = 400 / 159 * (v + w) ∧
        s = 400 / 159 * (v + w) / 16 + v :=
      ⟨s - M / 16, 23 / 50 * M - s, by linarith, by linarith, by ring, by ring⟩
    refine le_of_le_of_eq (b := 7230366457532416 / 63550819956659085 * v ^ 4 +
      38631712017795584 / 12710163991331817 * v ^ 3 * w +
      24053643333510400 / 4236721330443939 * v ^ 2 * w ^ 2 +
      2685053550545000 / 12710163991331817 * v * w ^ 3 +
      756188653765625 / 12710163991331817 * w ^ 4) (by positivity) (by ring)

/-- The subsolution. -/
noncomputable def subsol (M s : ℝ) : ℝ :=
  M + 2 + 3 / 5 * s - 9 / 20 * s ^ 2 / M - 13 / 10 * s ^ 3 / M ^ 2

theorem subsol_step {s M : ℝ} (hM : 138 ≤ M) (hs : 0 ≤ s) (h : 50 * s ≤ 23 * M) :
    subsol M (s + 1) * ((M - s) * M) ≤ subsol M s * ((M - s - 1 - 8064 / 20885) * (M + 2)) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ M = 138 + u := ⟨M - 138, by linarith, by ring⟩
  have h1 := quartic_nonneg hs h
  have h2 : 0 ≤ 376337 / 104425 * s ^ 3 + 92329 / 4803550 * s ^ 2 * u ^ 2 +
      276987 / 104425 * s ^ 2 * u + 16015691 / 994334850 * s * u ^ 3 +
      42799011 / 9607100 * s * u ^ 2 + 64334269 / 208850 * s * u +
      72067 / 8838532 * u ^ 4 + 6545127 / 1921420 * u ^ 3 + 9906336 / 20885 * u ^ 2 +
      459769149 / 20885 * u := by positivity
  have h3 : 0 < 138 + u := by linarith
  have h4 : (subsol (138 + u) s * ((138 + u - s - 1 - 8064 / 20885) * (138 + u + 2)) -
      subsol (138 + u) (s + 1) * ((138 + u - s) * (138 + u))) * (138 + u) ^ 2 =
      13 / 5 * s ^ 4 - 793223 / 208850 * (138 + u) * s ^ 3 +
        578167 / 384284 * (138 + u) ^ 2 * s ^ 2 - 14693843 / 99433485 * (138 + u) ^ 3 * s +
          50661 / 8838532 * (138 + u) ^ 4 +
          (376337 / 104425 * s ^ 3 + 92329 / 4803550 * s ^ 2 * u ^ 2 +
      276987 / 104425 * s ^ 2 * u + 16015691 / 994334850 * s * u ^ 3 +
      42799011 / 9607100 * s * u ^ 2 + 64334269 / 208850 * s * u +
      72067 / 8838532 * u ^ 4 + 6545127 / 1921420 * u ^ 3 + 9906336 / 20885 * u ^ 2 +
      459769149 / 20885 * u) := by
    rw [subsol, subsol]
    field_simp
    ring
  have h5 := h4 ▸ add_nonneg h1 h2
  have h6 := nonneg_of_mul_nonneg_left h5 (by positivity)
  linarith

/-- The lower bound for the second moments. -/
theorem subsol_le {M : ℕ} [NeZero M] (hM : 138 ≤ M) (m : ℕ) (hm : 50 * m ≤ 23 * M + 50) :
    subsol M m ≤ ((M : ℝ) - m) * (1 + 2 / (M : ℝ)) ^ (m + 1) *
      avg M (pth (sg (M := M)) 1 (1152 / 4177) m) := by
  have hM' : (138 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  induction m with
  | zero =>
    have e : pth (sg (M := M)) 1 (1152 / 4177) 0 = fun _ => 1 := by
      funext w
      simp [pth]
    rw [e, avg_const (Fintype.card_fin M), subsol]
    refine le_of_eq ?_
    push_cast
    field_simp
    ring
  | succ m ih =>
    have ih := ih (by omega)
    have h1 := pth_step sg_cases (Fintype.card_fin M) m (by omega)
    have hm' : 50 * (m : ℝ) ≤ 23 * M := by exact_mod_cast (by omega : 50 * m ≤ 23 * M)
    have h2 := subsol_step hM' m.cast_nonneg hm'
    have h3 : (0 : ℝ) < M - m := by linarith
    have h4 : (0 : ℝ) < M - m - 1 := by linarith
    have h5 : (0 : ℝ) < M - m - 1 - 8064 / 20885 := by linarith
    push_cast
    generalize avg M (pth (sg (M := M)) 1 (1152 / 4177) m) = u at *
    generalize avg M (pth (sg (M := M)) 1 (1152 / 4177) (m + 1)) = u' at *
    have h6 : (1 : ℝ) - 8064 / 20885 / (M - m - 1) =
        (M - m - 1 - 8064 / 20885) / (M - m - 1) := by field_simp
    rw [h6, div_mul_eq_mul_div, div_le_iff₀ h4] at h1
    refine le_of_mul_le_mul_right ?_ (mul_pos h3 hM0)
    calc subsol M (m + 1) * ((M - m) * M) ≤
          subsol M m * ((M - m - 1 - 8064 / 20885) * (M + 2)) := h2
      _ ≤ (M - m) * (1 + 2 / M) ^ (m + 1) * u * ((M - m - 1 - 8064 / 20885) * (M + 2)) := by
          gcongr
      _ = (M - m) * (1 + 2 / M) ^ (m + 1) * (M + 2) * ((M - m - 1 - 8064 / 20885) * u) := by ring
      _ ≤ (M - m) * (1 + 2 / M) ^ (m + 1) * (M + 2) * (u' * (M - m - 1)) := by gcongr
      _ = (M - (m + 1)) * (1 + 2 / M) ^ (m + 1 + 1) * u' * ((M - m) * M) := by
          rw [pow_succ _ (m + 1)]
          field_simp
          ring

/-- The growth of the all-word averages is negligible. -/
theorem growth_le {M : ℕ} (hM : 138 ≤ M) {D : ℝ} (hD : 0 ≤ D) (hD1 : D ≤ 1) (r : ℕ) (hr : r ≤ M) :
    ((M : ℝ) + 1) * (1 + 1152 / 3025 * D / (M : ℝ) ^ 2) ^ r ≤ M + 1 + 2 / 5 * D * r / M := by
  have hM' : (138 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have h1 : (1 + 1152 / 3025 * D / (M : ℝ) ^ 2) ^ r ≤ 1 + 39 / 100 * D * r / (M : ℝ) ^ 2 := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hr' : (r : ℝ) ≤ M := by exact_mod_cast (by omega : r ≤ M)
      have h2 : D * r / (M : ℝ) ^ 2 ≤ 1 / 138 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_le_mul hD1 hr' (by positivity) zero_le_one]
      have h3 : 0 ≤ D / (M : ℝ) ^ 2 := by positivity
      calc (1 + 1152 / 3025 * D / (M : ℝ) ^ 2) ^ (r + 1) ≤
            (1 + 39 / 100 * D * r / (M : ℝ) ^ 2) * (1 + 1152 / 3025 * D / (M : ℝ) ^ 2) := by
            rw [pow_succ]
            gcongr
            exact ih (by omega)
        _ = 1 + 39 / 100 * D * r / (M : ℝ) ^ 2 + 1152 / 3025 * (D / (M : ℝ) ^ 2) *
              (1 + 39 / 100 * (D * r / (M : ℝ) ^ 2)) := by ring
        _ ≤ 1 + 39 / 100 * D * r / (M : ℝ) ^ 2 + 1152 / 3025 * (D / (M : ℝ) ^ 2) *
              (1 + 39 / 100 * (1 / 138)) := by gcongr
        _ ≤ 1 + 39 / 100 * D * r / (M : ℝ) ^ 2 + 39 / 100 * (D / (M : ℝ) ^ 2) := by linarith
        _ = _ := by
          push_cast
          ring
  calc ((M : ℝ) + 1) * (1 + 1152 / 3025 * D / (M : ℝ) ^ 2) ^ r ≤
        (M + 1) * (1 + 39 / 100 * D * r / (M : ℝ) ^ 2) := by gcongr
    _ = M + 1 + 39 / 100 * ((M + 1) / M) * (D * r / M) := by field_simp
    _ ≤ M + 1 + 2 / 5 * (D * r / M) := by
        have h2 : ((M : ℝ) + 1) / M ≤ 139 / 138 := by
          rw [div_le_div_iff₀ hM0 (by norm_num)]
          linarith
        have h3 : 0 ≤ D * r / (M : ℝ) := by positivity
        nlinarith
    _ = _ := by ring

/-- The lower bound for the sum of the gains. -/
noncomputable def gainPoly (K x A B C : ℝ) : ℝ :=
  -A*K^3*x/3 + A*K^2/2 + A*K*x/3 - A*K/2 + B*K^4*x/4 - B*K^3*x/6 - B*K^3/3 - B*K^2*x/4 + B*K^2/2 +
    B*K*x/6 - B*K/6 + C*K^5*x/5 - C*K^4*x/4 - C*K^4/4 - C*K^3*x/6 + C*K^3/2 + C*K^2*x/4 -
      C*K^2/4 - C*K*x/30 - K^2*x/2 - K*x/2 + K

theorem sum_gainPoly (x A B C : ℝ) (K : ℕ) :
    ∑ r ∈ range K, (1 - (r + 1) * x) * (1 + A * r - B * r ^ 2 - C * r ^ 3) =
      gainPoly K x A B C := by
  induction K with
  | zero => simp [gainPoly]
  | succ K ih =>
    rw [sum_range_succ, ih, gainPoly, gainPoly]
    push_cast
    ring

/-- The loss for `y = 9 / 64`. -/
theorem sum_loss (K : ℕ) :
    ∑ r ∈ range K, ((K : ℝ) - 1 - r) * (9 / 64 * (9 / 64) ^ r) ≤ 9 / 55 * K := by
  have h1 : ∀ K : ℕ, ∑ r ∈ range K, (9 / 64 * (9 / 64) ^ r : ℝ) ≤ 9 / 55 := by
    intro K
    have : ∑ r ∈ range K, (9 / 64 * (9 / 64) ^ r : ℝ) = 9 / 55 - 9 / 55 * (9 / 64) ^ K := by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [sum_range_succ, ih]
        ring
    rw [this]
    have : (0 : ℝ) ≤ (9 / 64) ^ K := by positivity
    linarith
  rw [← sum_triangle]
  calc _ ≤ ∑ _q ∈ range K, (9 / 55 : ℝ) := sum_le_sum fun q _ => h1 q
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring

/-- The inequality fails if the closed bound at `M₀ ≤ M` is positive. -/
theorem not_holds_of_closed {M K d : ℕ} (hd : 3 ≤ d) {M₀ : ℝ} (hM : 138 ≤ M₀) (hMM : M₀ ≤ M)
    (hK : 50 * (K : ℝ) ≤ 23 * M₀ + 50) (hMk : 300 * (K + 1) ≤ M ^ 2)
    (hF : 128 / 55 * (K : ℝ) < 657 / 4177 * gainPoly K (57 / (500 * ((K : ℝ) + 1)))
      (3 / 5 - 2 / 5 / M₀) (9 / 20 / M₀) (13 / 10 / M₀ ^ 2)) :
    ¬ WeakVarHolds (M + 2) (K + 1) d := by
  have hMR : (138 : ℝ) ≤ M := hM.trans hMM
  have hM' : 138 ≤ M := by exact_mod_cast hMR
  have hM0 : (0 : ℝ) < M := by linarith
  have hM₀ : 0 < M₀ := by linarith
  have : NeZero M := ⟨by omega⟩
  have hKM : 50 * K ≤ 23 * M + 50 := by
    have : 50 * (K : ℝ) ≤ 23 * M + 50 := by linarith
    exact_mod_cast this
  have hD : 0 ≤ ∑ b : Fin M, sg b := by rcases sum_sg_cases (M := M) with h | h <;> simp [h]
  have hD1 : ∑ b : Fin M, sg b ≤ 1 := by rcases sum_sg_cases (M := M) with h | h <;> simp [h]
  refine not_holds_of_gain hd hM' (by omega) hMk (hl := 0) le_rfl ?_ (q := fun r => (9 / 64) ^ r)
    (fun r hr => ⟨pth_upper sg_cases sum_sg_cases (by norm_num) (by norm_num) (Fintype.card_fin M) r
      (by omega), ?_⟩) ?_
  · have : 57 / (500 * ((K : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
    have h2 : 0 ≤ 1 - 57 / (500 * ((K : ℝ) + 1)) := by linarith
    rw [zero_pow two_ne_zero]
    positivity
  · rw [zero_pow r.succ_ne_zero, zero_mul]
    positivity
  · set x : ℝ := 57 / (500 * ((K : ℝ) + 1)) with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      rw [hx, div_le_one (by positivity)]
      linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
    set D := ∑ b : Fin M, sg b
    have hsum : ∑ r ∈ range K, (1 - (r + 1) * x) * (1 + (3 / 5 - 2 / 5 / M₀) * r -
        9 / 20 / M₀ * r ^ 2 - 13 / 10 / M₀ ^ 2 * r ^ 3) ≤
        ∑ r ∈ range K, (1 - x) ^ (r + 1) *
          (((M : ℝ) - r) * (1 + 2 / (M : ℝ)) ^ (r + 1) *
            avg M (pth (sg (M := M)) 1 (1152 / 4177) r) -
              (M + 1) * (1 + 1152 / 3025 * D / (M : ℝ) ^ 2) ^ r) := by
      refine sum_le_sum fun r hr => ?_
      have hr := mem_range.mp hr
      have h1 := subsol_le hM' r (by omega)
      have h2 := growth_le hM' hD hD1 r (by omega)
      have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
      have hr1 : (r : ℝ) / M₀ ≤ 23 / 50 := by
        have : ((r + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hr
        push_cast at this
        rw [div_le_div_iff₀ hM₀ (by norm_num)]
        linarith
      have h3 : 1 + (3 / 5 - 2 / 5 / M₀) * r - 9 / 20 / M₀ * r ^ 2 - 13 / 10 / M₀ ^ 2 * r ^ 3 ≤
          subsol M r - (M + 1 + 2 / 5 * D * r / M) := by
        have e1 : 2 / 5 * D * r / (M : ℝ) ≤ 2 / 5 / M₀ * r := by
          calc 2 / 5 * D * r / (M : ℝ) ≤ 2 / 5 * 1 * r / M₀ := by gcongr
            _ = _ := by ring
        have e2 : 9 / 20 * (r : ℝ) ^ 2 / M ≤ 9 / 20 / M₀ * r ^ 2 := by
          calc 9 / 20 * (r : ℝ) ^ 2 / M ≤ 9 / 20 * (r : ℝ) ^ 2 / M₀ := by gcongr
            _ = _ := by ring
        have e3 : 13 / 10 * (r : ℝ) ^ 3 / (M : ℝ) ^ 2 ≤ 13 / 10 / M₀ ^ 2 * r ^ 3 := by
          calc 13 / 10 * (r : ℝ) ^ 3 / (M : ℝ) ^ 2 ≤ 13 / 10 * (r : ℝ) ^ 3 / M₀ ^ 2 := by gcongr
            _ = _ := by ring
        rw [subsol]
        linarith
      have h4 : 0 ≤ 1 + (3 / 5 - 2 / 5 / M₀) * r - 9 / 20 / M₀ * r ^ 2 -
          13 / 10 / M₀ ^ 2 * r ^ 3 := by
        have e1 : 2 / 5 / M₀ ≤ 2 / 5 / 138 := by gcongr
        have e2 : 9 / 20 / M₀ * (r : ℝ) ^ 2 ≤ 9 / 20 * (23 / 50) * r := by
          calc 9 / 20 / M₀ * (r : ℝ) ^ 2 = 9 / 20 * (r / M₀) * r := by ring
            _ ≤ _ := by gcongr
        have e3 : 13 / 10 / M₀ ^ 2 * (r : ℝ) ^ 3 ≤ 13 / 10 * (23 / 50) ^ 2 * r := by
          calc 13 / 10 / M₀ ^ 2 * (r : ℝ) ^ 3 = 13 / 10 * (r / M₀) ^ 2 * r := by ring
            _ ≤ _ := by gcongr
        nlinarith
      have h5 : 1 - (r + 1) * x ≤ (1 - x) ^ (r + 1) := by
        have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -x) (r + 1)
        push_cast at this
        rw [← sub_eq_add_neg] at this
        linarith
      calc _ ≤ (1 - x) ^ (r + 1) * (1 + (3 / 5 - 2 / 5 / M₀) * r - 9 / 20 / M₀ * r ^ 2 -
            13 / 10 / M₀ ^ 2 * r ^ 3) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ (1 - x) ^ (r + 1) := pow_nonneg (by linarith) _
          refine mul_le_mul_of_nonneg_left ?_ this
          linarith
    rw [sum_gainPoly] at hsum
    have := sum_loss K
    linarith

end AutoMath.WeakVarAllK
