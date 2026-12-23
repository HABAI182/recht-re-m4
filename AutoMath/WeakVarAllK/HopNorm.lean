module

public import AutoMath.WeakVarAllK.HopFamily
public import AutoMath.WeakVarAllK.HopCheck
public import Mathlib.Data.List.GetD

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The norm of the average over independent letters

The integer check bounds the sum of `‖B … B x‖²` over all words by a weighted sum of squares of the
coordinates of `x`.
-/

@[expose] public section

open Matrix Finset

namespace AutoMath.WeakVarAllK

open AutoMath.WeakVarSmallBand (iid)

theorem div_le_succ (a b : ℕ) : (a : ℝ) / (b : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [div_le_iff₀ (by exact_mod_cast hb), mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ a hb).le

/-- One step for the weights, tested against nonnegative numbers `F`. -/
theorem hopStep_sound (z : ℕ) (ys : List ℕ) (i c y : ℕ) (f : List ℕ → ℕ → Bool)
    (h : hopStep z ys i c y f = true) : ∃ a l, f (a :: l) ((y :: ys).getD ys.length 0) = true ∧
      l.length = ys.length ∧ ∀ F : ℕ → ℝ, (∀ j, 0 ≤ F j) →
        c * F i + ∑ j ∈ range ys.length, (25 * ((y :: ys).getD j 0 : ℝ) +
            16 * ((y :: ys).getD (j + 1) 0 : ℝ)) / (1600 * (((i + j : ℕ) : ℝ) + 1) ^ 2) *
              (F (i + j) + 16 / 25 * F (i + j + 1)) +
          (((y :: ys).getD ys.length 0 : ℝ) / 2 ^ 18 + z) * F (i + ys.length) ≤
        ∑ j ∈ range (ys.length + 1), ((a :: l).getD j 0 : ℝ) * F (i + j) := by
  induction ys generalizing i c y f with
  | nil =>
    rw [hopStep, forceN_eq] at h
    refine ⟨_, [], h, rfl, fun F hF => ?_⟩
    have h1 : (y : ℝ) / 2 ^ 18 ≤ ((y / 2 ^ 18 + 1 : ℕ) : ℝ) := by
      have := div_le_succ y (2 ^ 18)
      rwa [Nat.cast_pow, Nat.cast_ofNat] at this
    have h2 := mul_le_mul_of_nonneg_right h1 (hF i)
    simp only [List.length_nil, range_zero, sum_empty, zero_add, sum_range_one,
      List.getD_cons_zero, add_zero, Nat.cast_add] at h2 ⊢
    linarith
  | cons y' ys ih =>
    rw [hopStep, forceN_eq, forceN_eq] at h
    obtain ⟨a, l, h1, h2, h3⟩ := ih _ _ _ _ h
    refine ⟨_, a :: l, h1, by simp [h2], fun F hF => ?_⟩
    have h4 := h3 F hF
    rw [List.length_cons, sum_range_succ', sum_range_succ' _ (ys.length + 1)]
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    have h5 : ∀ j, i + 1 + j = i + (j + 1) := fun j => by omega
    simp only [h5, List.getD_cons_succ] at h4
    have h6 := mul_le_mul_of_nonneg_right
      (div_le_succ (25 * y + 16 * y') (1600 * (i + 1) ^ 2)) (hF i)
    have h7 := mul_le_mul_of_nonneg_right
      (div_le_succ (16 * (25 * y + 16 * y')) (40000 * (i + 1) ^ 2)) (hF (i + 1))
    have h8 : ((16 * (25 * y + 16 * y') : ℕ) : ℝ) / ((40000 * (i + 1) ^ 2 : ℕ) : ℝ) =
        (25 * y + 16 * y') / (1600 * ((i : ℝ) + 1) ^ 2) * (16 / 25) := by
      push_cast
      field_simp
      ring
    rw [h8] at h7
    have h9 : ((25 * y + 16 * y' : ℕ) : ℝ) / ((1600 * (i + 1) ^ 2 : ℕ) : ℝ) =
        (25 * y + 16 * y') / (1600 * ((i : ℝ) + 1) ^ 2) := by
      push_cast
      rfl
    rw [h9] at h6
    rw [Nat.cast_add _ c]
    linarith

variable {L N m Z : ℕ} {h : Fin L → ℝ} {β ξ n : ℝ} {p : ℕ}

/-- The weights that belong to the integers of the check. -/
noncomputable def wt (p : ℕ) (l : List ℕ) (z : ℕ) : Fin (L + 1) ⊕ Fin N → ℝ
  | .inl i => (l.getD i 0 : ℝ) / 10 ^ 15
  | .inr _ => z / (p * (4 / 3 * 10 ^ 12))

/-- All letters. -/
noncomputable def fam (h : Fin L → ℝ) (β ξ : ℝ) :
    (Fin L × Bool × Fin m) ⊕ (Fin N ⊕ Fin Z) →
      Matrix (Fin (L + 1) ⊕ Fin N) (Fin (L + 1) ⊕ Fin N) ℝ :=
  Sum.elim (hop h) (jump β ξ)

theorem jump_ne (r : Fin N) : (.inl (Fin.last L) : Fin (L + 1) ⊕ Fin N) ≠ .inr r :=
  Sum.inl_ne_inr

variable (hn : 0 ≤ n) (hp : 0 < p)
  (hh : ∀ i, 2 * (m : ℝ) * h i ^ 2 = n * (1 / (64 * ((i : ℝ) + 1) ^ 2)))
  (hβ : 2 * β ^ 2 = n / 2 ^ 18) (hξ : ξ ^ 2 * N = 2 * (p / 1500) * 2 ^ 18)
  (hP : 2 * ((p : ℝ) / 1500) * ξ ^ 2 ≤ 1 / 2 ^ 18)

include hβ hξ in
theorem sum_jump_le {Y : Fin (L + 1) ⊕ Fin N → ℝ} {y z : ℝ} (hy : Y (.inl (Fin.last L)) = y)
    (hz : ∀ r, Y (.inr r) = z) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (x : Fin (L + 1) ⊕ Fin N → ℝ) :
    ∑ c : Fin N ⊕ Fin Z, wsq Y (jump β ξ c *ᵥ x) ≤ n * ((ξ ^ 2 * y + z) *
      (2 * (p / 1500) * x (.inl (Fin.last L)) ^ 2 + 1 / 2 ^ 18 * ∑ r, x (.inr r) ^ 2)) := by
  have h0 : ∑ c : Fin Z, wsq Y (jump (L := L) (N := N) β ξ (.inr c) *ᵥ x) = 0 :=
    sum_eq_zero fun c _ => by simp [jump, wsq]
  rw [Fintype.sum_sum_type, h0, add_zero]
  simp only [jump, wsq_two (jump_ne _), hy, hz]
  have h1 : ∀ r : Fin N, β ^ 2 * (ξ * x (.inl (Fin.last L)) + 1 * x (.inr r)) ^ 2 *
      (ξ ^ 2 * y + 1 ^ 2 * z) ≤ (2 * β ^ 2 * (ξ ^ 2 * y + z)) *
        (ξ ^ 2 * x (.inl (Fin.last L)) ^ 2 + x (.inr r) ^ 2) := by
    intro r
    have h2 : 0 ≤ β ^ 2 * (ξ ^ 2 * y + z) := by positivity
    have h3 := mul_le_mul_of_nonneg_left (add_sq_le (a := ξ * x (.inl (Fin.last L)))
      (b := x (.inr r))) h2
    linarith
  refine (sum_le_sum fun r _ => h1 r).trans (le_of_eq ?_)
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hβ]
  linear_combination n / 2 ^ 18 * (ξ ^ 2 * y + z) * x (.inl (Fin.last L)) ^ 2 * hξ

include hn hp hh hβ hξ hP in
/-- One step of the recursion. -/
theorem step_le (y : ℕ) (ys : List ℕ) (hys : ys.length = L) (z : ℕ) (f : List ℕ → ℕ → Bool)
    (hf : hopStep z ys 0 0 y f = true) : ∃ a l, f (a :: l) ((y :: ys).getD L 0) = true ∧
      l.length = L ∧ ∀ z' : ℕ, ((z : ℝ) * 2 ^ 18 + ((y :: ys).getD L 0 : ℕ)) / 2 ^ 36 ≤ z' →
        ∀ x, ∑ c, wsq (wt p (y :: ys) z) (fam (m := m) (N := N) (Z := Z) h β ξ c *ᵥ x) ≤
          n * wsq (wt p (a :: l) z') x := by
  obtain ⟨a, l, h1, h2, h3⟩ := hopStep_sound z ys 0 0 y f hf
  rw [hys] at h1 h2 h3
  refine ⟨a, l, h1, h2, fun z' hz' x => ?_⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  let F : ℕ → ℝ := fun j => if hj : j < L + 1 then x (.inl ⟨j, hj⟩) ^ 2 else 0
  have hF : ∀ j, 0 ≤ F j := fun j => by
    by_cases hj : j < L + 1
    · simp only [F, hj, dite_true]
      positivity
    · simp only [F, hj, dite_false, le_refl]
  have hF' : ∀ j : Fin (L + 1), x (.inl j) ^ 2 = F j := fun j => by
    simp only [F, j.2, dite_true]
  have h4 := h3 F hF
  rw [fam, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have h5 := sum_jump_le (Z := Z) hβ hξ (Y := wt p (y :: ys) z)
    (y := (((y :: ys).getD L 0 : ℕ) : ℝ) / 10 ^ 15) (z := z / (p * (4 / 3 * 10 ^ 12))) rfl
    (fun _ => rfl)
    (by positivity) (by positivity) x
  rw [sum_hop hh]
  refine (add_le_add_right h5 _).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hn
  rw [wsq, Fintype.sum_sum_type]
  simp only [hF', wt, Fin.val_last, Fin.val_castSucc, Fin.val_succ]
  rw [Fin.sum_univ_eq_sum_range (fun j => 1 / (64 * ((j : ℝ) + 1) ^ 2) *
      (((y :: ys).getD j 0 : ℝ) / 10 ^ 15 + 16 / 25 * (((y :: ys).getD (j + 1) 0 : ℝ) / 10 ^ 15)) *
        (F j + 16 / 25 * F (j + 1))) L,
    Fin.sum_univ_eq_sum_range (fun j => ((a :: l).getD j 0 : ℝ) / 10 ^ 15 * F j) (L + 1), ← mul_sum]
  have h6 : ∑ j ∈ range L, 1 / (64 * ((j : ℝ) + 1) ^ 2) * (((y :: ys).getD j 0 : ℝ) / 10 ^ 15 +
      16 / 25 * (((y :: ys).getD (j + 1) 0 : ℝ) / 10 ^ 15)) * (F j + 16 / 25 * F (j + 1)) =
      1 / 10 ^ 15 * ∑ j ∈ range L, (25 * ((y :: ys).getD j 0 : ℝ) +
        16 * ((y :: ys).getD (j + 1) 0 : ℝ)) / (1600 * ((j : ℝ) + 1) ^ 2) *
          (F j + 16 / 25 * F (j + 1)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have h7 : ∑ j ∈ range (L + 1), ((a :: l).getD j 0 : ℝ) / 10 ^ 15 * F j =
      1 / 10 ^ 15 * ∑ j ∈ range (L + 1), ((a :: l).getD j 0 : ℝ) * F j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [h6, h7]
  simp only [zero_add, Nat.cast_zero, zero_mul] at h4
  have hR : 0 ≤ ∑ r : Fin N, x (.inr r) ^ 2 := sum_nonneg fun r _ => sq_nonneg _
  generalize ∑ r : Fin N, x (.inr r) ^ 2 = R at *
  generalize ((y :: ys).getD L 0) = e at *
  have h8 : (ξ ^ 2 * ((e : ℝ) / 10 ^ 15) + z / (p * (4 / 3 * 10 ^ 12))) * (2 * (p / 1500)) ≤
      1 / 10 ^ 15 * ((e : ℝ) / 2 ^ 18 + z) := by
    have h9 := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ (e : ℝ) / 10 ^ 15)
    have h10 : (z : ℝ) / (p * (4 / 3 * 10 ^ 12)) * (2 * (p / 1500)) = 1 / 10 ^ 15 * z := by
      field_simp
      ring
    linarith
  have h11 : (ξ ^ 2 * ((e : ℝ) / 10 ^ 15) + z / (p * (4 / 3 * 10 ^ 12))) * (1 / 2 ^ 18) ≤
      z' / (p * (4 / 3 * 10 ^ 12)) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h8
      (by norm_num : (0 : ℝ) ≤ 10 ^ 15 / 2 ^ 18)).trans (le_trans (le_of_eq ?_) hz'))
    · ring
    · ring
  have h12 := mul_le_mul_of_nonneg_right h8 (hF L)
  have h13 := mul_le_mul_of_nonneg_right h11 hR
  have h14 := mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 15)
  linarith

include hn hp hh hβ hξ hP in
theorem loop_le (k j : ℕ) (y : ℕ) (ys : List ℕ) (hys : ys.length = L) (z : ℕ)
    (hk : hopLoop p k y ys z = true)
    (hj : ∀ x, iid (fam (m := m) (N := N) (Z := Z) h β ξ) j x ≤
      n ^ j * wsq (wt p (y :: ys) z) x) (x : Fin (L + 1) ⊕ Fin N → ℝ) :
    iid (fam (m := m) (N := N) (Z := Z) h β ξ) (j + k) x ≤ n ^ (j + k) * (9 / 10 * (x ⬝ᵥ x)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  induction k generalizing j y ys z with
  | zero =>
    refine (hj x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hopLoop, hopFin, Bool.and_eq_true, List.all_eq_true] at hk
    rw [← wsq_one, wsq, wsq, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Pi.one_apply, one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rcases i with i | r
    · have hi : (i : ℕ) < (y :: ys).length := by
        rw [List.length_cons, hys]
        exact i.2
      have h1 := Nat.le_of_ble_eq_true (hk.1 _ (List.getElem_mem hi))
      rw [wt, List.getD_eq_getElem _ _ hi, div_le_iff₀ (by positivity)]
      have h2 : (((y :: ys)[(i : ℕ)] : ℕ) : ℝ) ≤ ((9 * 10 ^ 14 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    · have h1 := Nat.le_of_ble_eq_true hk.2
      rw [wt, div_le_iff₀ (by positivity)]
      have h2 : ((30 * z : ℕ) : ℝ) ≤ ((36 * 10 ^ 12 * p : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      linarith
  | succ k ih =>
    rw [hopLoop] at hk
    obtain ⟨a, l, h1, h2, h3⟩ := step_le (Z := Z) hn hp hh hβ hξ hP y ys hys z _ hk
    rw [forceN_eq] at h1
    change hopLoop p k a l ((z * 2 ^ 18 + (y :: ys).getD L 0) / 2 ^ 36 + 1) = true at h1
    rw [show j + (k + 1) = j + 1 + k by omega]
    refine ih (j + 1) a l h2 _ h1 fun x => ?_
    calc _ ≤ ∑ c, n ^ j * wsq (wt p (y :: ys) z) (fam h β ξ c *ᵥ x) := sum_le_sum fun c _ => hj _
      _ ≤ n ^ j * (n * wsq
          (wt p (a :: l) ((z * 2 ^ 18 + (y :: ys).getD L 0) / 2 ^ 36 + 1)) x) := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left (h3 _ ?_ x) (by positivity)
          have := div_le_succ (z * 2 ^ 18 + (y :: ys).getD L 0) (2 ^ 36)
          rwa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at this
      _ = _ := by ring

end AutoMath.WeakVarAllK
