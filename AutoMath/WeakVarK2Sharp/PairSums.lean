module

public import AutoMath.WeakVarK2Sharp.PairPoly
public import Mathlib.Algebra.BigOperators.Fin

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Sums over tables

A vector of the model is a number `f` and an `n × n` table `X` with zero diagonal. The main result
is `sum_eval`: the conjugates of an invariant form `k` by the `n` matrices of the model sum to the
form `step p k`.
-/

@[expose] public section

open Finset

namespace AutoMath.WeakVarK2Sharp

/-- The value of an invariant form on the vector `(f, X)`. -/
def Form.eval {n : ℕ} (k : Form ℝ) (f : ℝ) (X : Fin n → Fin n → ℝ) : ℝ :=
  k.ff * f ^ 2 + k.fs * (f * ∑ i, ∑ j, X i j) + k.ss * (∑ i, ∑ j, X i j) ^ 2 +
    k.rr * ∑ i, (∑ j, X i j) * ∑ j, X i j + k.rc * ∑ i, (∑ j, X i j) * ∑ j, X j i +
    k.cc * ∑ i, (∑ j, X j i) * ∑ j, X j i + k.nn * ∑ i, ∑ j, X i j * X i j +
    k.mm * ∑ i, ∑ j, X i j * X j i

variable {n : ℕ}

/-- The indicator of the index `a`. -/
def ind (a i : Fin n) : ℝ := if i = a then 1 else 0

theorem sum_ind (a : Fin n) : ∑ i, ind a i = 1 := by simp [ind]

theorem sum_ind_mul (a : Fin n) (F : Fin n → ℝ) : ∑ i, ind a i * F i = F a := by simp [ind]

theorem sum_mul_ind (y : Fin n → ℝ) (j : Fin n) : ∑ c, y c * ind c j = y j := by simp [ind]

/-- Removing one term from a sum. -/
theorem sum_off (F : Fin n → ℝ) (i : Fin n) : ∑ j, (if i = j then 0 else F j) = ∑ j, F j - F i := by
  have h : ∀ j, (if i = j then 0 else F j) = F j - if i = j then F j else 0 := by
    intro j
    split_ifs <;> simp
  simp [h]

/-! ### One matrix -/

section Local

variable (a : Fin n) (y : Fin n → ℝ)

/-- A linear form in the indicator of `a` and `y`. -/
def lin (u : ℝ × ℝ × ℝ) (i : Fin n) : ℝ := u.1 * ind a i + u.2.1 * y i + u.2.2

theorem sum_lin (u : ℝ × ℝ × ℝ) : ∑ i, lin a y u i = u.1 + u.2.1 * ∑ i, y i + n * u.2.2 := by
  simp [lin, sum_add_distrib, ← mul_sum, sum_ind]

theorem sum_lin_mul (hy : y a = 0) (u v : ℝ × ℝ × ℝ) :
    ∑ i, lin a y u i * lin a y v i = lq (n : ℝ) (∑ i, y i ^ 2) (∑ i, y i) u v := by
  have h : ∀ i, lin a y u i * lin a y v i =
      (u.1 * v.1 + u.1 * v.2.2 + u.2.2 * v.1) * ind a i + u.2.1 * v.2.1 * y i ^ 2 +
        (u.2.1 * v.2.2 + u.2.2 * v.2.1) * y i + u.2.2 * v.2.2 := by
    intro i
    by_cases hi : i = a
    · subst hi
      simp only [lin, ind, hy, ite_true]
      ring
    · simp only [lin, ind, hi, ite_false]
      ring
  simp only [h, sum_add_distrib, ← mul_sum, sum_ind, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, lq]
  ring

theorem sum_sum_lin_mul (hy : y a = 0) (b c d b' c' d' : ℝ × ℝ × ℝ) :
    ∑ i, ∑ j, lin a y (lin a y b i, lin a y c i, lin a y d i) j *
      lin a y (lin a y b' i, lin a y c' i, lin a y d' i) j =
      lq2 (n : ℝ) (∑ i, y i ^ 2) (∑ i, y i) b c d b' c' d' := by
  simp only [sum_lin_mul a y hy]
  simp only [lq]
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_lin_mul a y hy, lq2]

variable (p : Par ℝ) (x : ℝ)

/-- The table of `x g_a + ∑ c, y c w_ac`, without the condition on the diagonal. -/
def full (i j : Fin n) : ℝ :=
  lin a y (lin a y (0, p.e2, x * p.h1 + (∑ c, y c) * p.e4) i, lin a y (p.e1, 0, p.e6) i,
    lin a y (x * p.h0 + (∑ c, y c) * p.e3, p.e5, x * p.h2 + (∑ c, y c) * p.e7) i) j

theorem full_swap (i j : Fin n) : full a y p x j i =
    lin a y (lin a y (0, p.e1, x * p.h0 + (∑ c, y c) * p.e3) i, lin a y (p.e2, 0, p.e5) i,
      lin a y (x * p.h1 + (∑ c, y c) * p.e4, p.e6, x * p.h2 + (∑ c, y c) * p.e7) i) j := by
  simp only [full, lin]
  ring

theorem full_diag (hy : y a = 0) (i : Fin n) :
    full a y p x i i = lin a y (diagT p x (∑ c, y c)) i := by
  by_cases hi : i = a
  · subst hi
    simp only [full, lin, ind, hy, diagT, ite_true]
    ring
  · simp only [full, lin, ind, hi, diagT, ite_false]
    ring

theorem sum_row (hn : p.n = n) (hy : y a = 0) (i : Fin n) :
    ∑ j, (if i = j then 0 else full a y p x i j) = lin a y (rowT p x (∑ c, y c)) i := by
  rw [sum_off, full_diag a y p x hy]
  simp only [full]
  rw [sum_lin]
  simp only [lin, rowT, diagT, hn]
  ring

theorem sum_col (hn : p.n = n) (hy : y a = 0) (i : Fin n) :
    ∑ j, (if j = i then 0 else full a y p x j i) = lin a y (colT p x (∑ c, y c)) i := by
  simp only [eq_comm (b := i)]
  rw [sum_off (fun j => full a y p x j i), full_diag a y p x hy]
  simp only [full_swap]
  rw [sum_lin]
  simp only [lin, colT, diagT, hn]
  ring

theorem sum_sum_off (F : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, (if i = j then 0 else F i j) = ∑ i, ∑ j, F i j - ∑ i, F i i := by
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_off (F i) i

/-- The value of an invariant form on `x g_a + ∑ c, y c w_ac`. -/
theorem eval_local (k : Form ℝ) (hn : p.n = n) (hy : y a = 0) :
    k.eval (p.D * x) (fun i j => if i = j then 0 else full a y p x i j) =
      loc p k x (∑ c, y c) (∑ c, y c ^ 2) := by
  have h1 : ∑ i, ∑ j, (if i = j then 0 else full a y p x i j) *
      (if i = j then 0 else full a y p x i j) = sqT p x (∑ c, y c) (∑ c, y c ^ 2) := by
    have h : ∀ i j, (if i = j then 0 else full a y p x i j) *
        (if i = j then 0 else full a y p x i j) =
        if i = j then 0 else full a y p x i j * full a y p x i j := by
      intro i j
      split_ifs <;> simp
    simp only [h]
    rw [sum_sum_off fun i j => full a y p x i j * full a y p x i j]
    simp only [full_diag a y p x hy, sum_lin_mul a y hy]
    simp only [full, sum_sum_lin_mul a y hy, sqT, hn]
  have h2 : ∑ i, ∑ j, (if i = j then 0 else full a y p x i j) *
      (if j = i then 0 else full a y p x j i) = opT p x (∑ c, y c) (∑ c, y c ^ 2) := by
    have h : ∀ i j, (if i = j then 0 else full a y p x i j) *
        (if j = i then 0 else full a y p x j i) =
        if i = j then 0 else full a y p x i j * full a y p x j i := by
      intro i j
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
    have h' : ∑ i, ∑ j, full a y p x i j * full a y p x j i =
        lq2 (n : ℝ) (∑ c, y c ^ 2) (∑ c, y c) _ _ _ _ _ _ :=
      (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [full_swap a y p x i j, full]).trans
        (sum_sum_lin_mul a y hy _ _ _ _ _ _)
    simp only [h]
    rw [sum_sum_off fun i j => full a y p x i j * full a y p x j i, h']
    simp only [full_diag a y p x hy, sum_lin_mul a y hy, opT, hn]
  simp only [Form.eval, h1, h2, sum_row a y p x hn hy, sum_col a y p x hn hy,
    sum_lin_mul a y hy, sum_lin, loc, totT, hn]

end Local

theorem loc_eq (p : Par ℝ) (k : Form ℝ) (x s q : ℝ) :
    loc p k x s q = cxx p k * (x * x) + cxs p k * (x * s) + css p k * (s * s) + cqq p k * q := by
  simp only [cxx, cxs, css, cqq, loc, totT, rowT, colT, sqT, opT, diagT, lq2, lq]
  ring

/-! ### The sum over all matrices -/

section Global

variable (X : Fin n → Fin n → ℝ)

/-- A linear form in the row sum, the column sum and the total sum. -/
def lrc (u : ℝ × ℝ × ℝ) (i : Fin n) : ℝ :=
  u.1 * ∑ j, X i j + u.2.1 * ∑ j, X j i + u.2.2 * ∑ i, ∑ j, X i j

theorem sum_lrc (u : ℝ × ℝ × ℝ) :
    ∑ i, lrc X u i = (u.1 + u.2.1 + n * u.2.2) * ∑ i, ∑ j, X i j := by
  have h : ∑ i, ∑ j, X j i = ∑ i, ∑ j, X i j := sum_comm
  simp only [lrc, sum_add_distrib, ← mul_sum, h, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem sum_lrc_mul (u v : ℝ × ℝ × ℝ) : ∑ i, lrc X u i * lrc X v i =
    u.1 * v.1 * ∑ i, (∑ j, X i j) * ∑ j, X i j +
      (u.1 * v.2.1 + u.2.1 * v.1) * ∑ i, (∑ j, X i j) * ∑ j, X j i +
      u.2.1 * v.2.1 * ∑ i, (∑ j, X j i) * ∑ j, X j i +
      ((u.1 + u.2.1) * v.2.2 + u.2.2 * (v.1 + v.2.1) + n * u.2.2 * v.2.2) *
        (∑ i, ∑ j, X i j) ^ 2 := by
  have h : ∑ i, ∑ j, X j i = ∑ i, ∑ j, X i j := sum_comm
  have e : ∀ i, lrc X u i * lrc X v i =
      u.1 * v.1 * ((∑ j, X i j) * ∑ j, X i j) +
      (u.1 * v.2.1 + u.2.1 * v.1) * ((∑ j, X i j) * ∑ j, X j i) +
      u.2.1 * v.2.1 * ((∑ j, X j i) * ∑ j, X j i) +
      ((u.1 * v.2.2 + u.2.2 * v.1) * ∑ i, ∑ j, X i j) * ∑ j, X i j +
      ((u.2.1 * v.2.2 + u.2.2 * v.2.1) * ∑ i, ∑ j, X i j) * ∑ j, X j i +
      u.2.2 * v.2.2 * (∑ i, ∑ j, X i j) ^ 2 := by
    intro i
    simp only [lrc]
    ring
  simp only [e, sum_add_distrib, ← mul_sum, h, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- The sum of the squares of `⟨w_ac, X⟩`, without the condition `c ≠ a`. -/
theorem sum_sq (e1 e2 : ℝ) (P O : Fin n → ℝ) :
    ∑ a, ∑ c, (e1 * X a c + e2 * X c a + P a + O c) ^ 2 =
      (e1 ^ 2 + e2 ^ 2) * ∑ a, ∑ c, X a c * X a c + 2 * e1 * e2 * ∑ a, ∑ c, X a c * X c a +
      2 * e1 * (∑ a, P a * ∑ c, X a c + ∑ a, O a * ∑ c, X c a) +
      2 * e2 * (∑ a, P a * ∑ c, X c a + ∑ a, O a * ∑ c, X a c) +
      n * ∑ a, P a * P a + n * ∑ a, O a * O a + 2 * (∑ a, P a) * ∑ a, O a := by
  have e : ∀ a c, (e1 * X a c + e2 * X c a + P a + O c) ^ 2 =
      e1 ^ 2 * (X a c * X a c) + e2 ^ 2 * (X c a * X c a) + 2 * e1 * e2 * (X a c * X c a) +
      2 * e1 * (P a * X a c) + 2 * e1 * (O c * X a c) + 2 * e2 * (P a * X c a) +
      2 * e2 * (O c * X c a) + P a * P a + O c * O c + 2 * (P a * O c) := by
    intro a c
    ring
  have h1 : ∑ a, ∑ c, X c a * X c a = ∑ a, ∑ c, X a c * X a c := sum_comm
  have h2 : ∑ a, ∑ c, O c * X a c = ∑ a, O a * ∑ c, X c a := by
    rw [sum_comm]
    simp only [mul_sum]
  have h3 : ∑ a, ∑ c, O c * X c a = ∑ a, O a * ∑ c, X a c := by
    rw [sum_comm]
    simp only [mul_sum]
  have h4 : ∑ a, P a * (n * P a) = n * ∑ a, P a * P a := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by ring
  simp only [e, sum_add_distrib, ← mul_sum, h1, h2, h3, ← sum_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [h4]
  ring

variable (p : Par ℝ)

/-- The table of `g_a`. -/
def gT (a i j : Fin n) : ℝ := if i = j then 0 else p.h0 * ind a i + p.h1 * ind a j + p.h2

/-- The table of `w_ac`, which is zero for `c = a`. -/
def wT (a c i j : Fin n) : ℝ :=
  if a = c then 0 else if i = j then 0 else
    p.e1 * (ind a i * ind c j) + p.e2 * (ind c i * ind a j) + p.e3 * ind a i + p.e4 * ind a j +
      p.e5 * ind c i + p.e6 * ind c j + p.e7

variable {X}

theorem sum_gT (hX : ∀ i, X i i = 0) (a : Fin n) :
    ∑ i, ∑ j, gT p a i j * X i j = lrc X (p.h0, p.h1, p.h2) a := by
  have e : ∀ i j, gT p a i j * X i j =
      p.h0 * (ind a i * X i j) + p.h1 * (ind a j * X i j) + p.h2 * X i j := by
    intro i j
    by_cases hij : i = j
    · simp [gT, hij, hX]
    · simp only [gT, hij, ite_false]
      ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_ind_mul, lrc]

theorem sum_wT (hX : ∀ i, X i i = 0) (a c : Fin n) :
    ∑ i, ∑ j, wT p a c i j * X i j = if a = c then 0 else
      p.e1 * X a c + p.e2 * X c a + lrc X (p.e3, p.e4, p.e7) a + lrc X (p.e5, p.e6, 0) c := by
  by_cases hac : a = c
  · simp [wT, hac]
  have e : ∀ i j, wT p a c i j * X i j =
      p.e1 * (ind a i * (ind c j * X i j)) + p.e2 * (ind c i * (ind a j * X i j)) +
      p.e3 * (ind a i * X i j) + p.e4 * (ind a j * X i j) + p.e5 * (ind c i * X i j) +
      p.e6 * (ind c j * X i j) + p.e7 * X i j := by
    intro i j
    by_cases hij : i = j
    · simp [wT, hij, hX]
    · simp only [wT, hij, hac, ite_false]
      ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_ind_mul, lrc, hac, ite_false]
  ring

/-- The table of `x g_a + ∑ c, y c w_ac`. -/
theorem comb_eq (a : Fin n) (y : Fin n → ℝ) (hy : y a = 0) (x : ℝ) (i j : Fin n) :
    x * gT p a i j + ∑ c, y c * wT p a c i j = if i = j then 0 else full a y p x i j := by
  by_cases hij : i = j
  · simp [gT, wT, hij]
  have e : ∀ c, y c * wT p a c i j =
      p.e1 * ind a i * (y c * ind c j) + p.e2 * ind a j * (y c * ind c i) +
      (p.e3 * ind a i + p.e4 * ind a j + p.e7) * y c + p.e5 * (y c * ind c i) +
      p.e6 * (y c * ind c j) := by
    intro c
    by_cases hc : a = c
    · subst hc
      simp [hy]
    · simp only [wT, hc, hij, ite_false]
      ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_mul_ind, gT, hij, ite_false, full, lin]
  ring

/-- The conjugates of an invariant form by the matrices of the model sum to `step p k`. -/
theorem sum_eval (k : Form ℝ) (hn : p.n = n) (hX : ∀ i, X i i = 0) (f : ℝ) :
    ∑ a, k.eval (p.D * (p.D * f + ∑ i, ∑ j, gT p a i j * X i j)) (fun i j =>
      (p.D * f + ∑ i, ∑ j, gT p a i j * X i j) * gT p a i j +
        ∑ c, (∑ i, ∑ j, wT p a c i j * X i j) * wT p a c i j) = (step p k).eval f X := by
  have hz : ∀ a, p.e1 * X a a + p.e2 * X a a + lrc X (p.e3, p.e4, p.e7) a +
      lrc X (p.e5, p.e6, 0) a = lrc X (p.e3 + p.e5, p.e4 + p.e6, p.e7) a := by
    intro a
    rw [hX]
    simp only [lrc]
    ring
  have hs : ∀ a, ∑ c, ∑ i, ∑ j, wT p a c i j * X i j = lrc X (sig p) a := by
    intro a
    simp only [sum_wT p hX]
    rw [sum_off, hz]
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_lrc]
    simp only [lrc, sig, hn]
    ring
  have hq : ∑ a, ∑ c, (∑ i, ∑ j, wT p a c i j * X i j) ^ 2 =
      ∑ a, ∑ c, (p.e1 * X a c + p.e2 * X c a + lrc X (p.e3, p.e4, p.e7) a +
        lrc X (p.e5, p.e6, 0) c) ^ 2 -
      ∑ a, lrc X (p.e3 + p.e5, p.e4 + p.e6, p.e7) a *
        lrc X (p.e3 + p.e5, p.e4 + p.e6, p.e7) a := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [sum_wT p hX, ite_pow, zero_pow two_ne_zero]
    rw [sum_off, hz]
    ring
  have hl : ∀ a, k.eval (p.D * (p.D * f + ∑ i, ∑ j, gT p a i j * X i j)) (fun i j =>
      (p.D * f + ∑ i, ∑ j, gT p a i j * X i j) * gT p a i j +
        ∑ c, (∑ i, ∑ j, wT p a c i j * X i j) * wT p a c i j) =
      cxx p k * (p.D * f) ^ 2 + 2 * cxx p k * (p.D * f) * lrc X (p.h0, p.h1, p.h2) a +
      cxx p k * (lrc X (p.h0, p.h1, p.h2) a * lrc X (p.h0, p.h1, p.h2) a) +
      cxs p k * (p.D * f) * lrc X (sig p) a +
      cxs p k * (lrc X (p.h0, p.h1, p.h2) a * lrc X (sig p) a) +
      css p k * (lrc X (sig p) a * lrc X (sig p) a) +
      cqq p k * ∑ c, (∑ i, ∑ j, wT p a c i j * X i j) ^ 2 := by
    intro a
    have hy : ∑ i, ∑ j, wT p a a i j * X i j = 0 := by simp [wT]
    simp only [comb_eq p a (fun c => ∑ i, ∑ j, wT p a c i j * X i j) hy]
    rw [eval_local a (fun c => ∑ i, ∑ j, wT p a c i j * X i j) p _ k hn hy, loc_eq, hs,
      sum_gT p hX]
    ring
  have hR : ∀ u, ∑ a, lrc X u a * ∑ c, X a c = ∑ a, lrc X u a * lrc X (1, 0, 0) a := by
    intro u
    simp [lrc]
  have hC : ∀ u, ∑ a, lrc X u a * ∑ c, X c a = ∑ a, lrc X u a * lrc X (0, 1, 0) a := by
    intro u
    simp [lrc]
  simp only [hl, sum_add_distrib, ← mul_sum, hq, sum_sq, hR, hC]
  simp only [sum_lrc_mul, sum_lrc, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Form.eval,
    step, tot, hn]
  ring

end Global

end AutoMath.WeakVarK2Sharp
