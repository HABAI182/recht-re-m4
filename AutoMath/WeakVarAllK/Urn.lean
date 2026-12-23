module

public import AutoMath.WeakVarAllK.PermAvg
public import Mathlib.Tactic.Linarith

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Signs drawn without replacement

The `M` labels carry signs `σ` with sum `0` or `1`. Write `σ_i` for the sign of the `i`-th letter
of a random enumeration, and `pth a b m = ∏ i < m, (a + b σ_i σ_{i+1})`.

* `avg (pth 1 κ (m + 1)) ≥ (1 - (7 κ / 5) / (M - m - 1)) avg (pth 1 κ m)` for `κ = 1152 / 4177`.
  This follows from `avg (pth σ' σ'') ≥ - avg (pth) / (R - 1)` for two fresh signs out of `R`.
* `avg (pth y 1 m) ≤ y ^ m`. Up to a factor, the average of `σ_0 pth 1 y m σ_{m+1}` is the average
  of a cyclically invariant product times `S (D - S)`, where `S` is the sum of the signs used and
  `D ∈ {0, 1}` is the sum of all signs. This is not positive, because `S` is an integer.
-/

@[expose] public section

open Finset

namespace AutoMath.WeakVarAllK

theorem rot_bij (m : ℕ) : (∀ i ∈ range (m + 1), rotFun (m + 1) i ∈ range (m + 1)) ∧
    Set.InjOn (rotFun (m + 1)) (range (m + 1)) ∧
      Set.SurjOn (rotFun (m + 1)) (range (m + 1)) (range (m + 1)) := by
  have h1 : ∀ i ∈ range (m + 1), rotFun (m + 1) i ∈ range (m + 1) := by
    intro i hi
    have := mem_range.mp hi
    rw [mem_range, rotFun]
    split_ifs <;> omega
  have h2 : Set.InjOn (rotFun (m + 1)) (range (m + 1)) := by
    intro i hi j hj hij
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    unfold rotFun at hij
    split_ifs at hij <;> omega
  exact ⟨h1, h2, surjOn_of_injOn_of_card_le _ h1 h2 le_rfl⟩

variable {β : Type*} (σ : β → ℝ)

/-- The product of `a + b σ_i σ_{i+1}` along the first `m` edges. -/
def pth (a b : ℝ) (m : ℕ) (w : ℕ → β) : ℝ := ∏ i ∈ range m, (a + b * (σ (w i) * σ (w (i + 1))))

theorem pth_succ (a b : ℝ) (m : ℕ) (w : ℕ → β) :
    pth σ a b (m + 1) w = pth σ a b m w * (a + b * (σ (w m) * σ (w (m + 1)))) :=
  prod_range_succ _ _

theorem pth_depOn (a b : ℝ) (m : ℕ) : DepOn (m + 1) (pth σ a b m) := fun w w' h => by
  refine prod_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [h i (by omega), h (i + 1) (by omega)]

variable {σ} (hσ : ∀ b, σ b = 1 ∨ σ b = -1)

include hσ

theorem sign_mul_self (b : β) : σ b * σ b = 1 := by
  rcases hσ b with h | h <;> simp [h]

theorem sign_mul (b c : β) : σ b * σ c = 1 ∨ σ b * σ c = -1 := by
  rcases hσ b with h | h <;> rcases hσ c with h' | h' <;> simp [h, h']

theorem pth_nonneg {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (m : ℕ) (w : ℕ → β) : 0 ≤ pth σ 1 κ m w := by
  refine prod_nonneg fun i _ => ?_
  rcases sign_mul hσ (w i) (w (i + 1)) with h | h <;> rw [h] <;> linarith

/-- `y + s = s (1 + y s)` for a sign `s`. -/
theorem pth_flip (y : ℝ) (m : ℕ) (w : ℕ → β) :
    pth σ y 1 m w = σ (w 0) * σ (w m) * pth σ 1 y m w := by
  induction m with
  | zero => simp [pth, sign_mul_self hσ]
  | succ m ih =>
    rw [pth_succ, pth_succ, ih]
    have h1 := sign_mul_self hσ (w m)
    have h2 := sign_mul_self hσ (w (m + 1))
    linear_combination (σ (w 0) * pth σ 1 y m w * σ (w (m + 1))) * h1 -
      (σ (w 0) * pth σ 1 y m w * y * σ (w m)) * h2

section Average

variable [Fintype β] [DecidableEq β] {M : ℕ} [NeZero M]

omit hσ [DecidableEq β] [NeZero M] in
theorem rest_const (hM : Fintype.card β = M) (r : ℕ) (w : ℕ → β) :
    rest (fun _ : β => (1 : ℝ)) r w = M - r := by
  simp [rest, hM]

/-- Two fresh signs. -/
theorem fresh_signs (hM : Fintype.card β = M) {r : ℕ} (hr : r + 1 < M) {F : (ℕ → β) → ℝ}
    (hF : DepOn r F) (h0 : ∀ w, 0 ≤ F w) :
    -avg M (fun w => F w * σ (w r) * σ (w (r + 1))) ≤ avg M F / ((M : ℝ) - r - 1) := by
  have h1 := avg_fresh_two hr hF σ
  have hr' : (0 : ℝ) < (M : ℝ) - r - 1 := by
    have : ((r + 1 : ℕ) : ℝ) < M := by exact_mod_cast hr
    push_cast at this
    linarith
  have h2 : (fun a => σ a ^ 2) = fun _ : β => (1 : ℝ) := by
    funext a
    rw [pow_two, sign_mul_self hσ]
  simp only [h2, rest_const hM] at h1
  have h3 : avg M (fun w => -(((M : ℝ) - r) * F w)) ≤
      avg M (fun w => F w * (rest σ r w ^ 2 - (M - r))) :=
    avg_mono fun e => by nlinarith [mul_nonneg (h0 (ord e)) (sq_nonneg (rest σ r (ord e)))]
  have h4 : avg M (fun w => -(((M : ℝ) - r) * F w)) = -(((M : ℝ) - r) * avg M F) := by
    have := avg_mul_left (n := M) (-((M : ℝ) - r)) F
    rw [neg_mul] at this
    rw [← this]
    exact avg_congr fun e => by ring
  rw [h4, ← h1, mul_assoc] at h3
  have h5 : (0 : ℝ) < M - r := by linarith
  rw [le_div_iff₀ hr']
  have h6 := le_of_mul_le_mul_left (by linarith : ((M : ℝ) - r) *
    -(((M : ℝ) - r - 1) * avg M (fun w => F w * σ (w r) * σ (w (r + 1)))) ≤
      ((M : ℝ) - r) * avg M F) h5
  linarith

/-- The averages `avg (pth 1 κ m)` decrease slowly. -/
theorem pth_lower (hM : Fintype.card β = M) (m : ℕ) (hm : m + 13 ≤ M) :
    0 ≤ avg M (pth σ 1 (1152 / 4177) m) ∧
      -avg M (fun w => pth σ 1 (1152 / 4177) m w * σ (w m) * σ (w (m + 1))) ≤
        7 / 5 / ((M : ℝ) - m - 1) * avg M (pth σ 1 (1152 / 4177) m) := by
  have hP := pth_nonneg hσ (κ := 1152 / 4177) (by norm_num) (by norm_num)
  have h0 : ∀ m, 0 ≤ avg M (pth σ 1 (1152 / 4177) m) := fun m =>
    mul_nonneg (by positivity) (sum_nonneg fun e _ => hP m _)
  refine ⟨h0 m, ?_⟩
  induction m with
  | zero =>
    have h1 := fresh_signs hσ hM (r := 0) (by omega) (F := fun _ => 1) (fun _ _ _ => rfl)
      fun _ => zero_le_one
    have hM' : (13 : ℝ) ≤ M := by exact_mod_cast (by omega : 13 ≤ M)
    have e : pth σ 1 (1152 / 4177) 0 = fun _ => 1 := by
      funext w
      simp [pth]
    simp only [e, avg_const hM, Nat.cast_zero, sub_zero, mul_one] at h1 ⊢
    refine h1.trans ?_
    gcongr
    · linarith
    · norm_num
  | succ m ih =>
    have ih := ih (by omega)
    have h1 := fresh_signs hσ hM (r := m + 1) (by omega) (pth_depOn σ 1 (1152 / 4177) m) (hP m)
    have h2 := avg_fresh_eq (n := M) (r := m + 1) (j := m + 2) (by omega) (by omega)
      ((pth_depOn σ 1 (1152 / 4177) m).mul (G := fun w => σ (w m))
        fun w w' h => by simp only [h m m.lt_succ_self]) σ
    have h3 : avg M (fun w => pth σ 1 (1152 / 4177) (m + 1) w * σ (w (m + 1)) * σ (w (m + 2))) =
        avg M (fun w => pth σ 1 (1152 / 4177) m w * σ (w (m + 1)) * σ (w (m + 2))) +
          1152 / 4177 * avg M (fun w => pth σ 1 (1152 / 4177) m w * σ (w m) * σ (w (m + 2))) := by
      rw [← avg_mul_left, ← avg_add]
      refine avg_congr fun e => ?_
      rw [pth_succ]
      linear_combination (pth σ 1 (1152 / 4177) m (ord e) * (1152 / 4177) * σ (ord e m) *
        σ (ord e (m + 2))) * sign_mul_self hσ (ord e (m + 1))
    have h4 : avg M (pth σ 1 (1152 / 4177) (m + 1)) = avg M (pth σ 1 (1152 / 4177) m) +
        1152 / 4177 * avg M (fun w => pth σ 1 (1152 / 4177) m w * σ (w m) * σ (w (m + 1))) := by
      rw [← avg_mul_left, ← avg_add]
      refine avg_congr fun e => ?_
      rw [pth_succ]
      ring
    have hR : (13 : ℝ) ≤ (M : ℝ) - m - 1 := by
      have : ((m + 1 + 13 : ℕ) : ℝ) ≤ M := by exact_mod_cast hm
      push_cast at this
      linarith
    have hu := h0 m
    push_cast at h1 ⊢
    rw [show (M : ℝ) - (m + 1) - 1 = M - m - 1 - 1 by ring] at h1 ⊢
    rw [h3, h2, h4]
    generalize avg M (pth σ 1 (1152 / 4177) m) = u at *
    generalize avg M (fun w => pth σ 1 (1152 / 4177) m w * σ (w m) * σ (w (m + 1))) = z at *
    generalize avg M (fun w => pth σ 1 (1152 / 4177) m w * σ (w (m + 1)) * σ (w (m + 1 + 1))) = a
      at *
    generalize (M : ℝ) - m - 1 = R at *
    have hR0 : 0 < R := by linarith
    have hR1 : 0 < R - 1 := by linarith
    rw [div_mul_eq_mul_div (7 / 5 : ℝ) R, le_div_iff₀ hR0] at ih
    rw [le_div_iff₀ hR1] at h1
    rw [div_mul_eq_mul_div (7 / 5 : ℝ) (R - 1), le_div_iff₀ hR1]
    have h5 : -z * (R - 1 + 7 / 5) * R ≤ 7 / 5 * u * (R - 1 + 7 / 5) := by nlinarith
    have h6 : 1152 / 4177 * (7 / 5 * u * (R - 1 + 7 / 5)) ≤ 2 / 5 * u * R := by nlinarith
    have h7 : 1152 / 4177 * (-z * (R - 1 + 7 / 5)) ≤ 2 / 5 * u := by
      refine le_of_mul_le_mul_right ?_ hR0
      linarith
    linarith

/-- One step for the averages `avg (pth 1 κ m)`. -/
theorem pth_step (hM : Fintype.card β = M) (m : ℕ) (hm : m + 13 ≤ M) :
    (1 - 8064 / 20885 / ((M : ℝ) - m - 1)) * avg M (pth σ 1 (1152 / 4177) m) ≤
      avg M (pth σ 1 (1152 / 4177) (m + 1)) := by
  obtain ⟨h0, h1⟩ := pth_lower hσ hM m hm
  have h4 : avg M (pth σ 1 (1152 / 4177) (m + 1)) = avg M (pth σ 1 (1152 / 4177) m) +
      1152 / 4177 * avg M (fun w => pth σ 1 (1152 / 4177) m w * σ (w m) * σ (w (m + 1))) := by
    rw [← avg_mul_left, ← avg_add]
    refine avg_congr fun e => ?_
    rw [pth_succ]
    ring
  rw [h4]
  have h5 : 8064 / 20885 / ((M : ℝ) - m - 1) = 1152 / 4177 * (7 / 5 / ((M : ℝ) - m - 1)) := by
    ring
  rw [h5]
  linarith

/-! ### The cyclic product -/

/-- The cyclic product on the first `m + 1` letters. -/
def pcyc (σ : β → ℝ) (y : ℝ) (m : ℕ) (w : ℕ → β) : ℝ :=
  ∏ i ∈ range (m + 1), (1 + y * (σ (w i) * σ (w (rotFun (m + 1) i))))

omit hσ [Fintype β] [DecidableEq β] in
theorem pcyc_eq (y : ℝ) (m : ℕ) (w : ℕ → β) :
    pcyc σ y m w = pth σ 1 y m w * (1 + y * (σ (w m) * σ (w 0))) := by
  rw [pcyc, prod_range_succ, pth]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [rotFun, ite_eq_left (by omega)]
  · rw [rotFun, ite_eq_right (by omega), ite_eq_left rfl]

/-- The average of `pth y 1 m` is at most `y ^ m`. -/
theorem pth_upper (hD : ∑ b, σ b = 0 ∨ ∑ b, σ b = 1) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1)
    (hM : Fintype.card β = M) (m : ℕ) (hm : m < M) : avg M (pth σ y 1 m) ≤ y ^ m := by
  induction m with
  | zero =>
    have e : pth σ y 1 0 = fun _ => 1 := by
      funext w
      simp [pth]
    simp [e, avg_const hM]
  | succ m ih =>
    have ih := ih (by omega)
    have h2 : avg M (pth σ y 1 (m + 1)) = y * avg M (pth σ y 1 m) +
        avg M (fun w => σ (w 0) * pth σ 1 y m w * σ (w (m + 1))) := by
      rw [← avg_mul_left, ← avg_add]
      refine avg_congr fun e => ?_
      rw [pth_succ, pth_flip hσ]
      linear_combination (σ (ord e 0) * pth σ 1 y m (ord e) * σ (ord e (m + 1))) *
        sign_mul_self hσ (ord e m)
    have hF : DepOn (m + 1) fun w => σ (w 0) * pth σ 1 y m w :=
      DepOn.mul (F := fun w => σ (w 0)) (fun w w' h => by simp only [h 0 m.succ_pos])
        (pth_depOn σ 1 y m)
    have h3 := avg_fresh (n := M) hm hF σ
    have hR : DepOn (m + 1) (rest σ (m + 1)) := rest_depOn σ (m + 1)
    have hrot : ∀ w : ℕ → β, ∑ i ∈ range (m + 1), σ (w (rotFun (m + 1) i)) =
        ∑ i ∈ range (m + 1), σ (w i) := fun w =>
      sum_nbij (rotFun (m + 1)) (rot_bij m).1 (rot_bij m).2.1 (rot_bij m).2.2 fun _ _ => rfl
    have hc : ∀ w : ℕ → β, pcyc σ y m (fun i => w (rotFun (m + 1) i)) = pcyc σ y m w := fun w =>
      prod_nbij (rotFun (m + 1)) (rot_bij m).1 (rot_bij m).2.1 (rot_bij m).2.2 fun _ _ => rfl
    have hcd : DepOn (m + 1) (pcyc σ y m) := fun w w' h => by
      rw [pcyc_eq, pcyc_eq, pth_depOn σ 1 y m w w' h, h m m.lt_succ_self, h 0 m.succ_pos]
    have h4 : ∀ i ≤ m, avg M (fun w => pcyc σ y m w * σ (w i) * rest σ (m + 1) w) =
        avg M (fun w => pcyc σ y m w * σ (w 0) * rest σ (m + 1) w) := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ihi =>
        rw [← ihi (by omega)]
        refine (avg_rot (l := m + 1) (by omega) ((hcd.mul (G := fun w => σ (w i))
          fun w w' h => by simp only [h i (by omega)]).mul hR) fun w => ?_).symm
        dsimp only
        rw [hc, rest, rest, hrot, show rotFun (m + 1) i = i + 1 by
          rw [rotFun, ite_eq_left (by omega)]]
    have h5 : (1 - y ^ 2) * avg M (fun w => σ (w 0) * pth σ 1 y m w * rest σ (m + 1) w) =
        (1 - y) * avg M (fun w => pcyc σ y m w * σ (w 0) * rest σ (m + 1) w) := by
      have h6 : (1 - y ^ 2) * avg M (fun w => σ (w 0) * pth σ 1 y m w * rest σ (m + 1) w) =
          avg M (fun w => pcyc σ y m w * σ (w 0) * rest σ (m + 1) w) -
            y * avg M (fun w => pcyc σ y m w * σ (w m) * rest σ (m + 1) w) := by
        rw [← avg_mul_left, ← avg_mul_left, ← avg_sub]
        refine avg_congr fun e => ?_
        rw [pcyc_eq]
        have e1 := sign_mul_self hσ (ord e 0)
        have e2 := sign_mul_self hσ (ord e m)
        linear_combination (-(pth σ 1 y m (ord e) * rest σ (m + 1) (ord e) * y * σ (ord e m))) * e1
          + (pth σ 1 y m (ord e) * rest σ (m + 1) (ord e) * y ^ 2 * σ (ord e 0)) * e2
      rw [h6, h4 m le_rfl]
      ring
    have h7 : ((m + 1 : ℕ) : ℝ) * avg M (fun w => pcyc σ y m w * σ (w 0) * rest σ (m + 1) w) ≤
        0 := by
      have h8 : ((m + 1 : ℕ) : ℝ) * avg M (fun w => pcyc σ y m w * σ (w 0) * rest σ (m + 1) w) =
          avg M (fun w => pcyc σ y m w * ((∑ i ∈ range (m + 1), σ (w i)) * rest σ (m + 1) w)) := by
        rw [← card_range (m + 1), ← nsmul_eq_mul, ← sum_const, card_range,
          ← sum_congr rfl fun i hi => h4 i (Nat.lt_succ_iff.mp (mem_range.mp hi)), ← avg_sum]
        refine avg_congr fun e => ?_
        rw [sum_mul, mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [h8, ← avg_const (n := M) hM 0]
      refine avg_mono fun e => mul_nonpos_of_nonneg_of_nonpos ?_ ?_
      · rw [pcyc_eq]
        refine mul_nonneg (pth_nonneg hσ h0 h1.le m _) ?_
        rcases sign_mul hσ (ord e m) (ord e 0) with h | h <;> rw [h] <;> linarith
      · have hz : ∀ l : ℕ, ∃ z : ℤ, ∑ i ∈ range l, σ (ord e i) = z := by
          intro l
          induction l with
          | zero => exact ⟨0, by simp⟩
          | succ l ihl =>
            obtain ⟨z, hz⟩ := ihl
            rw [sum_range_succ, hz]
            rcases hσ (ord e l) with h | h <;> rw [h]
            · exact ⟨z + 1, by push_cast; ring⟩
            · exact ⟨z - 1, by push_cast; ring⟩
        obtain ⟨z, hz⟩ := hz (m + 1)
        rw [rest, hz]
        rcases hD with h | h <;> rw [h]
        · nlinarith [mul_self_nonneg (z : ℝ)]
        · have : z * (1 - z) ≤ 0 := by
            rcases le_or_gt z 0 with h | h <;> nlinarith
          exact_mod_cast this
    have h8 : avg M (fun w => σ (w 0) * pth σ 1 y m w * σ (w (m + 1))) ≤ 0 := by
      have hm' : (0 : ℝ) < (M : ℝ) - (m + 1 : ℕ) := by
        rw [sub_pos]
        exact_mod_cast hm
      have h9 : avg M (fun w => pcyc σ y m w * σ (w 0) * rest σ (m + 1) w) ≤ 0 :=
        nonpos_of_mul_nonpos_right h7 (by positivity)
      have h10 : (1 - y ^ 2) * avg M (fun w => σ (w 0) * pth σ 1 y m w * rest σ (m + 1) w) ≤ 0 := by
        rw [h5]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h9
      have h11 := nonpos_of_mul_nonpos_right h10 (by nlinarith)
      rw [← h3] at h11
      exact nonpos_of_mul_nonpos_right h11 hm'
    rw [h2, pow_succ, mul_comm (y ^ m)]
    linarith [mul_le_mul_of_nonneg_left ih h0]

end Average

end AutoMath.WeakVarAllK
