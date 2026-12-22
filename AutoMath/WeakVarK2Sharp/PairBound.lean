module

public import AutoMath.WeakVarK2Sharp.PairSums
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Bounds for invariant forms

`eval_le` bounds an invariant form by a multiple of the squared norm. It uses the orthogonal
decomposition of the space of tables, in the form of three sums of squares: the symmetric and the
antisymmetric part of a table, with their best approximation by sums `u i + u j` and differences
`u i - u j` removed, and a quadratic form in the centred row and column sums.
-/

@[expose] public section

open Finset

namespace AutoMath.WeakVarK2Sharp

variable {n : ℕ} {X : Fin n → Fin n → ℝ}

/-- The symmetric part. -/
theorem sym_bound (hX : ∀ i, X i i = 0) (hn : 2 < n) :
    0 ≤ ((n : ℝ) - 1) * (n - 2) * (∑ i, ∑ j, X i j * X i j + ∑ i, ∑ j, X i j * X j i) -
      (n - 1) * (∑ i, (∑ j, X i j) * ∑ j, X i j + 2 * ∑ i, (∑ j, X i j) * ∑ j, X j i +
        ∑ i, (∑ j, X j i) * ∑ j, X j i) + 2 * (∑ i, ∑ j, X i j) ^ 2 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hm : 0 < ((n : ℝ) - 1) * (n - 2) := mul_pos (by linarith) (by linarith)
  obtain ⟨m, hmd⟩ : ∃ m : ℝ, m = ((n : ℝ) - 1) * (n - 2) := ⟨_, rfl⟩
  have h0 : 0 ≤ ∑ i, ∑ j, (if i = j then 0 else
      (m * X i j + m * X j i + lrc X (-(n - 1), -(n - 1), 1) i +
        lrc X (-(n - 1), -(n - 1), 1) j) ^ 2) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => by
      split_ifs
      · exact le_rfl
      · positivity
  rw [sum_sum_off fun i j => (m * X i j + m * X j i + lrc X (-(n - 1), -(n - 1), 1) i +
    lrc X (-(n - 1), -(n - 1), 1) j) ^ 2, sum_sq] at h0
  have hd : ∀ i, (m * X i i + m * X i i + lrc X (-(n - 1), -(n - 1), 1) i +
      lrc X (-(n - 1), -(n - 1), 1) i) ^ 2 =
      4 * (lrc X (-(n - 1), -(n - 1), 1) i * lrc X (-(n - 1), -(n - 1), 1) i) := by
    intro i
    rw [hX]
    ring
  have hR : ∀ u, ∑ a, lrc X u a * ∑ c, X a c = ∑ a, lrc X u a * lrc X (1, 0, 0) a := by
    intro u
    simp [lrc]
  have hC : ∀ u, ∑ a, lrc X u a * ∑ c, X c a = ∑ a, lrc X u a * lrc X (0, 1, 0) a := by
    intro u
    simp [lrc]
  simp only [hd, ← mul_sum, hR, hC, sum_lrc_mul, sum_lrc] at h0
  refine nonneg_of_mul_nonneg_right (h0.trans_eq ?_)
    (by linarith : 0 < 2 * (((n : ℝ) - 1) * (n - 2)))
  rw [hmd]
  ring

/-- The antisymmetric part. -/
theorem anti_bound (hn : 0 < n) :
    0 ≤ (n : ℝ) * (∑ i, ∑ j, X i j * X i j - ∑ i, ∑ j, X i j * X j i) -
      (∑ i, (∑ j, X i j) * ∑ j, X i j - 2 * ∑ i, (∑ j, X i j) * ∑ j, X j i +
        ∑ i, (∑ j, X j i) * ∑ j, X j i) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ ∑ i, ∑ j, ((n : ℝ) * X i j + -(n : ℝ) * X j i + lrc X (-1, 1, 0) i +
      lrc X (1, -1, 0) j) ^ 2 := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hR : ∀ u, ∑ a, lrc X u a * ∑ c, X a c = ∑ a, lrc X u a * lrc X (1, 0, 0) a := by
    intro u
    simp [lrc]
  have hC : ∀ u, ∑ a, lrc X u a * ∑ c, X c a = ∑ a, lrc X u a * lrc X (0, 1, 0) a := by
    intro u
    simp [lrc]
  rw [sum_sq] at h0
  simp only [hR, hC, sum_lrc_mul, sum_lrc] at h0
  refine nonneg_of_mul_nonneg_right (h0.trans_eq ?_) (by linarith : 0 < 2 * (n : ℝ))
  ring

/-- A positive definite form in the centred row and column sums. -/
theorem centred_bound (hn : 0 < n) {a b c : ℝ} (ha : 0 < a) (hd : 0 < 4 * a * c - b ^ 2) :
    0 ≤ (n : ℝ) * (a * ∑ i, (∑ j, X i j) * ∑ j, X i j + b * ∑ i, (∑ j, X i j) * ∑ j, X j i +
      c * ∑ i, (∑ j, X j i) * ∑ j, X j i) - (a + b + c) * (∑ i, ∑ j, X i j) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ ∑ i, (lrc X (2 * a * n, b * n, -(2 * a + b)) i *
      lrc X (2 * a * n, b * n, -(2 * a + b)) i +
      (4 * a * c - b ^ 2) * (lrc X (0, (n : ℝ), -1) i * lrc X (0, (n : ℝ), -1) i)) :=
    sum_nonneg fun i _ => add_nonneg (mul_self_nonneg _) (mul_nonneg hd.le (mul_self_nonneg _))
  simp only [sum_add_distrib, ← mul_sum, sum_lrc_mul] at h0
  refine nonneg_of_mul_nonneg_right (h0.trans_eq ?_) (by positivity : 0 < 4 * a * (n : ℝ))
  ring

/-- Five inequalities for the coefficients imply `k ≤ μ`. -/
theorem eval_le (p : Par ℝ) (k : Form ℝ) {μ f' r : ℝ} (hn : p.n = n) (hn2 : 2 < n)
    (hX : ∀ i, X i i = 0) (h : GoodForm p k μ f' r) (f : ℝ) :
    k.eval f X ≤ μ * (f ^ 2 + ∑ i, ∑ j, X i j * X i j) := by
  obtain ⟨ha, hb, h11, hdet, hff, hdt, -⟩ := h
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn2
  have h1 := mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
    (mul_nonneg ha.le (sym_bound hX hn2))
  have h2 := mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ))
    (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)) (by linarith : (0 : ℝ) ≤ (n : ℝ) - 2))
    (mul_nonneg hb.le (anti_bound (X := X) (by omega)))
  have h3 := centred_bound (X := X) (by omega) h11 hdet
  have h4 : 0 ≤ n * dff p k μ * f ^ 2 + n * dfs p k * (f * ∑ i, ∑ j, X i j) +
      dss p k μ * (∑ i, ∑ j, X i j) ^ 2 := by
    have h5 : 0 ≤ n * (2 * dff p k μ * f + dfs p k * ∑ i, ∑ j, X i j) ^ 2 +
        (4 * dff p k μ * dss p k μ - p.n * dfs p k ^ 2) * (∑ i, ∑ j, X i j) ^ 2 :=
      add_nonneg (by positivity) (mul_nonneg hdt.le (sq_nonneg _))
    refine nonneg_of_mul_nonneg_right (h5.trans_eq ?_) (by linarith : 0 < 4 * dff p k μ)
    rw [hn]
    ring
  have hpos : 0 < (n : ℝ) * (2 * n * (n - 1) * (n - 2)) :=
    mul_pos (by linarith) (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
  refine le_of_sub_nonneg (nonneg_of_mul_nonneg_right ?_ hpos)
  refine (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4).trans_eq ?_
  simp only [Form.eval, dff, dfs, dss, d11, d12, d22, hn]
  ring

/-! ### An invariant vector -/

/-- The table with entries `u` in row `a`, `v` in column `a`, `z` elsewhere, and zero diagonal. -/
def special (a : Fin n) (u v z : ℝ) (i j : Fin n) : ℝ :=
  if i = j then 0 else if i = a then u else if j = a then v else z

theorem special_eq (a : Fin n) (u v z : ℝ) (i j : Fin n) : special a u v z i j =
    if i = j then 0 else (u - z) * ind a i + (v - z) * ind a j + z := by
  unfold special ind
  split_ifs with h1 h2 h3 h3
  · rfl
  · exact absurd (h2.trans h3.symm) h1
  all_goals ring

theorem special_row (a : Fin n) (u v z : ℝ) (i : Fin n) : ∑ j, special a u v z i j =
    ((n - 1) * u - (v + (n - 2) * z)) * ind a i + (v + (n - 2) * z) := by
  simp only [special_eq]
  rw [sum_off fun j => (u - z) * ind a i + (v - z) * ind a j + z]
  simp only [sum_add_distrib, ← mul_sum, sum_ind, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem special_swap (a : Fin n) (u v z : ℝ) (i j : Fin n) :
    special a u v z j i = special a v u z i j := by
  rw [special_eq, special_eq]
  by_cases h : i = j
  · simp [h]
  · simp only [h, Ne.symm h, ite_false]
    ring

theorem special_col (a : Fin n) (u v z : ℝ) (i : Fin n) : ∑ j, special a u v z j i =
    ((n - 1) * v - (u + (n - 2) * z)) * ind a i + (u + (n - 2) * z) := by
  exact (sum_congr rfl fun j _ => special_swap a u v z i j).trans (special_row a v u z i)

theorem special_total (a : Fin n) (u v z : ℝ) : ∑ i, ∑ j, special a u v z i j =
    (n - 1) * (u + v + (n - 2) * z) := by
  simp only [special_row, sum_add_distrib, ← mul_sum, sum_ind, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem special_sq (a : Fin n) (u v z : ℝ) : ∑ i, ∑ j, special a u v z i j * special a u v z i j =
    (n - 1) * (u ^ 2 + v ^ 2) + (n - 1) * (n - 2) * z ^ 2 := by
  have h : ∀ i j, special a u v z i j * special a u v z i j =
      special a (u ^ 2) (v ^ 2) (z ^ 2) i j := by
    intro i j
    unfold special
    split_ifs <;> ring
  simp only [h, special_total]
  ring

theorem ind_self (a : Fin n) : ind a a = 1 := by simp [ind]

/-- The matrix with index `a` maps `(f; u, v, z)` to the vector `move p (f, u, v, z)`. -/
theorem special_move (p : Par ℝ) (hn : p.n = n) (a : Fin n) (f u v z : ℝ) :
    p.D * (p.D * f + ∑ i, ∑ j, gT p a i j * special a u v z i j) = (move p (f, u, v, z)).1 ∧
    ∀ i j, (p.D * f + ∑ i, ∑ j, gT p a i j * special a u v z i j) * gT p a i j +
        ∑ c, (∑ i, ∑ j, wT p a c i j * special a u v z i j) * wT p a c i j =
      special a (move p (f, u, v, z)).2.1 (move p (f, u, v, z)).2.2.1
        (move p (f, u, v, z)).2.2.2 i j := by
  have hX : ∀ i, special a u v z i i = 0 := fun i => by simp [special]
  have hx : p.D * f + ∑ i, ∑ j, gT p a i j * special a u v z i j = moveX p f u v z := by
    rw [sum_gT p hX]
    simp only [lrc, special_total]
    simp only [special_row, special_col, ind_self, moveX, hn]
    ring
  have hy : ∀ c, ∑ i, ∑ j, wT p a c i j * special a u v z i j =
      if a = c then 0 else moveY p u v z := by
    intro c
    rw [sum_wT p hX]
    by_cases hc : a = c
    · simp [hc]
    · have h1 : special a u v z a c = u := by simp [special, hc]
      have h2 : special a u v z c a = v := by simp [special, Ne.symm hc]
      have h3 : ind a c = 0 := by simp [ind, Ne.symm hc]
      simp only [hc, ite_false, h1, h2, lrc, special_total]
      simp only [special_row, special_col, ind_self, h3, moveY, hn]
      ring
  refine ⟨by rw [hx]; rfl, fun i j => ?_⟩
  rw [comb_eq p a (fun c => ∑ i, ∑ j, wT p a c i j * special a u v z i j) (by simp [wT]), hx,
    special_eq]
  by_cases hij : i = j
  · simp [hij]
  have hs : ∑ c, (∑ i, ∑ j, wT p a c i j * special a u v z i j) = (n - 1) * moveY p u v z := by
    simp only [hy]
    rw [sum_off fun _ => moveY p u v z]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [hij, ite_false, full, lin, hs]
  simp only [hy, move, hn]
  by_cases h1 : i = a
  · subst h1
    simp only [ind, hij, Ne.symm hij, ite_true, ite_false]
    ring
  · by_cases h2 : j = a
    · subst h2
      simp only [ind, hij, Ne.symm hij, ite_true, ite_false]
      ring
    · simp only [ind, h1, h2, Ne.symm h1, Ne.symm h2, ite_false]
      ring

/-- The value of an invariant form on `(f; r, r, r)`. -/
theorem eval_special (p : Par ℝ) (k : Form ℝ) (hn : p.n = n) (a : Fin n) (f r : ℝ) :
    k.eval f (special a r r r) = val p k f r := by
  have h : ∀ i j, special a r r r i j * special a r r r j i =
      special a r r r i j * special a r r r i j := by
    intro i j
    unfold special
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm hij]
  simp only [Form.eval, h, special_sq, special_total]
  simp only [special_row, special_col, val, hn]
  have e : ∀ i, ((n - 1) * r - (r + (n - 2) * r)) * ind a i + (r + (n - 2) * r) =
      ((n : ℝ) - 1) * r := by
    intro i
    ring
  simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end AutoMath.WeakVarK2Sharp
