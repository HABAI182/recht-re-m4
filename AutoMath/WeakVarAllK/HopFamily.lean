module

public import AutoMath.WeakVarAllK.HopWords

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Hops and jumps

The coordinates are `0, …, L` and `N` further ones. A hop is a multiple of the projection onto
`e i ± (4 / 5) e (i + 1)`, and a jump is a multiple of the projection onto `ξ e L + e' r`. The hops
at position `i` come with both signs and in `m` copies, and the squares of their scales add up to
`n / (64 (i + 1) ^ 2)`.
-/

@[expose] public section

open Matrix Finset

namespace AutoMath.WeakVarAllK

open AutoMath.WeakVarSmallBand (run)

section Two

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A multiple of the projection onto `a e p + b e q`. -/
def two (c : ℝ) (p q : ι) (a b : ℝ) : Matrix ι ι ℝ :=
  c • vecMulVec (a • Pi.single p 1 + b • Pi.single q 1) (a • Pi.single p 1 + b • Pi.single q 1)

theorem two_mulVec (c : ℝ) (p q : ι) (a b : ℝ) (x : ι → ℝ) (j : ι) : (two c p q a b *ᵥ x) j =
    c * (a * x p + b * x q) * (a * (if j = p then 1 else 0) + b * (if j = q then 1 else 0)) := by
  rw [two, smul_mulVec, vecMulVec_mulVec]
  simp only [add_dotProduct, smul_dotProduct, single_dotProduct, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, op_smul_eq_smul, one_mul]
  ring

omit [Fintype ι] in
theorem two_posSemidef {c : ℝ} (hc : 0 ≤ c) (p q : ι) (a b : ℝ) :
    (two c p q a b).PosSemidef := by
  refine PosSemidef.smul ?_ hc
  have := posSemidef_vecMulVec_self_star (a • Pi.single p 1 + b • Pi.single q 1 : ι → ℝ)
  simpa using this

/-- A weighted sum of squares. -/
def wsq (Y x : ι → ℝ) : ℝ := ∑ j, Y j * x j ^ 2

omit [DecidableEq ι] in
theorem wsq_one (x : ι → ℝ) : wsq 1 x = x ⬝ᵥ x := by
  simp [wsq, dotProduct, sq]

theorem wsq_two {p q : ι} (hpq : p ≠ q) (c a b : ℝ) (Y x : ι → ℝ) :
    wsq Y (two c p q a b *ᵥ x) =
      c ^ 2 * (a * x p + b * x q) ^ 2 * (a ^ 2 * Y p + b ^ 2 * Y q) := by
  have h : ∀ j, Y j * (two c p q a b *ᵥ x) j ^ 2 = c ^ 2 * (a * x p + b * x q) ^ 2 *
      (a ^ 2 * (if j = p then Y j else 0) + b ^ 2 * (if j = q then Y j else 0)) := by
    intro j
    rw [two_mulVec]
    by_cases h1 : j = p
    · have h2 : j ≠ q := fun h => hpq (h1.symm.trans h)
      simp only [h1, hpq, ite_true, ite_false]
      ring
    · by_cases h2 : j = q
      · simp only [h2, hpq.symm, ite_true, ite_false]
        ring
      · simp only [h1, h2, ite_false]
        ring
  rw [wsq, sum_congr rfl fun j _ => h j, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  simp

end Two

variable {L N m : ℕ}

/-- The sign of a hop times `4 / 5`. -/
noncomputable def hopSign (s : Bool) : ℝ := if s then 4 / 5 else -(4 / 5)

theorem hopSign_sq (s : Bool) : hopSign s ^ 2 = 16 / 25 := by
  cases s <;> norm_num [hopSign]

/-- The hops. -/
noncomputable def hop (h : Fin L → ℝ) (a : Fin L × Bool × Fin m) :
    Matrix (Fin (L + 1) ⊕ Fin N) (Fin (L + 1) ⊕ Fin N) ℝ :=
  two (h a.1) (.inl a.1.castSucc) (.inl a.1.succ) 1 (hopSign a.2.1)

/-- The jumps and some zero matrices. -/
def jump {Z : ℕ} (β ξ : ℝ) :
    Fin N ⊕ Fin Z → Matrix (Fin (L + 1) ⊕ Fin N) (Fin (L + 1) ⊕ Fin N) ℝ
  | .inl r => two β (.inl (Fin.last L)) (.inr r) ξ 1
  | .inr _ => 0

theorem hop_ne (i : Fin L) :
    (.inl i.castSucc : Fin (L + 1) ⊕ Fin N) ≠ .inl i.succ := by
  intro h
  exact absurd (Sum.inl_injective h) (Fin.castSucc_lt_succ).ne

section Hop

variable {h : Fin L → ℝ} {n : ℝ}
  (hh : ∀ i, 2 * (m : ℝ) * h i ^ 2 = n * (1 / (64 * ((i : ℝ) + 1) ^ 2)))

include hh

/-- One step of the hops for a weighted sum of squares. -/
theorem sum_hop (Y x : Fin (L + 1) ⊕ Fin N → ℝ) :
    ∑ a : Fin L × Bool × Fin m, wsq Y (hop h a *ᵥ x) =
      n * ∑ i : Fin L, 1 / (64 * ((i : ℝ) + 1) ^ 2) *
        (Y (.inl i.castSucc) + 16 / 25 * Y (.inl i.succ)) *
          (x (.inl i.castSucc) ^ 2 + 16 / 25 * x (.inl i.succ) ^ 2) := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [hop, wsq_two (hop_ne i), hopSign_sq, Fintype.sum_prod_type, Fintype.sum_bool,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [hopSign, ite_true, Bool.false_eq_true, ite_false]
  linear_combination (Y (.inl i.castSucc) + 16 / 25 * Y (.inl i.succ)) *
    (x (.inl i.castSucc) ^ 2 + 16 / 25 * x (.inl i.succ) ^ 2) * hh i

theorem hop_contr (hn : 0 ≤ n) (v : Fin (L + 1) ⊕ Fin N → ℝ) :
    ∑ a : Fin L × Bool × Fin m, (hop h a *ᵥ v) ⬝ᵥ (hop h a *ᵥ v) ≤ n * (v ⬝ᵥ v) := by
  simp only [← wsq_one]
  rw [sum_hop hh]
  refine mul_le_mul_of_nonneg_left ?_ hn
  have h1 : ∀ i : Fin L, 1 / (64 * ((i : ℝ) + 1) ^ 2) *
      ((1 : Fin (L + 1) ⊕ Fin N → ℝ) (.inl i.castSucc) +
        16 / 25 * (1 : Fin (L + 1) ⊕ Fin N → ℝ) (.inl i.succ)) *
          (v (.inl i.castSucc) ^ 2 + 16 / 25 * v (.inl i.succ) ^ 2) ≤
      1 / 2 * v (.inl i.castSucc) ^ 2 + 1 / 2 * v (.inl i.succ) ^ 2 := by
    intro i
    have h2 : 1 / (64 * ((i : ℝ) + 1) ^ 2) ≤ 1 / 64 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      nlinarith [(Nat.cast_nonneg i.1 : (0 : ℝ) ≤ (i.1 : ℝ))]
    have h3 : 0 ≤ v (.inl i.castSucc) ^ 2 + 16 / 25 * v (.inl i.succ) ^ 2 := by positivity
    simp only [Pi.one_apply]
    have := mul_le_mul_of_nonneg_right h2 h3
    nlinarith [sq_nonneg (v (.inl i.castSucc)), sq_nonneg (v (.inl i.succ))]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, wsq, Fintype.sum_sum_type]
  simp only [Pi.one_apply, one_mul]
  have h4 := Fin.sum_univ_castSucc fun j : Fin (L + 1) => v (.inl j) ^ 2
  have h5 := Fin.sum_univ_succ fun j : Fin (L + 1) => v (.inl j) ^ 2
  have h6 : 0 ≤ ∑ r : Fin N, v (.inr r) ^ 2 := sum_nonneg fun r _ => sq_nonneg _
  linarith [sq_nonneg (v (.inl (Fin.last L))), sq_nonneg (v (.inl 0))]

omit hh in
theorem hop_single (a : Fin L × Bool × Fin m) (v : Fin (L + 1) ⊕ Fin N → ℝ) :
    (hop h a *ᵥ v) ⬝ᵥ (hop h a *ᵥ v) ≤ (41 / 25) ^ 2 * h a.1 ^ 2 * (v ⬝ᵥ v) := by
  rw [← wsq_one, hop, wsq_two (hop_ne a.1), hopSign_sq]
  have h1 : v (.inl a.1.castSucc) ^ 2 + v (.inl a.1.succ) ^ 2 ≤ v ⬝ᵥ v := by
    rw [← wsq_one, wsq, ← sum_pair (f := fun j => v j ^ 2) (hop_ne (N := N) a.1)]
    simp only [Pi.one_apply, one_mul]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => sq_nonneg _
  have h2 : (1 * v (.inl a.1.castSucc) + hopSign a.2.1 * v (.inl a.1.succ)) ^ 2 ≤
      41 / 25 * (v (.inl a.1.castSucc) ^ 2 + v (.inl a.1.succ) ^ 2) := by
    have := hopSign_sq a.2.1
    have h3 := sq_nonneg (hopSign a.2.1 * v (.inl a.1.castSucc) - v (.inl a.1.succ))
    have e : (hopSign a.2.1 * v (.inl a.1.castSucc) - v (.inl a.1.succ)) ^ 2 +
        (1 * v (.inl a.1.castSucc) + hopSign a.2.1 * v (.inl a.1.succ)) ^ 2 =
          41 / 25 * (v (.inl a.1.castSucc) ^ 2 + v (.inl a.1.succ) ^ 2) := by
      linear_combination (v (.inl a.1.castSucc) ^ 2 + v (.inl a.1.succ) ^ 2) * this
    linarith
  simp only [Pi.one_apply]
  have h4 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num)))
    (sq_nonneg (h a.1))
  linarith

omit hh in
theorem sum_fourth (L : ℕ) : ∑ i ∈ range L, 1 / ((i : ℝ) + 1) ^ 4 ≤ 9 / 8 := by
  have key : ∀ L : ℕ, ∑ i ∈ range (L + 1), 1 / ((i : ℝ) + 1) ^ 4 ≤
      9 / 8 - 1 / (8 * ((L : ℝ) + 1)) := by
    intro L
    induction L with
    | zero => norm_num
    | succ L ih =>
      rw [sum_range_succ]
      have h1 : 1 / (((L + 1 : ℕ) : ℝ) + 1) ^ 4 ≤
          1 / (8 * ((L : ℝ) + 1)) - 1 / (8 * (((L + 1 : ℕ) : ℝ) + 1)) := by
        push_cast
        have hL : (0 : ℝ) ≤ L := L.cast_nonneg
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ ((L : ℝ) + 1 + 1) * (64 * ((L : ℝ) * (L * L + 6 * L + 4))) := by positivity
        nlinarith
      linarith
  rcases L with _ | L
  · norm_num
  · exact (key L).trans (sub_le_self _ (by positivity))

theorem hop_fourth (hn : 0 ≤ n) (hm : 0 < L → n ≤ (4 * L + 1) * (2 * m)) (hm0 : 0 < L → 0 < m) :
    ∑ a : Fin L × Bool × Fin m, ((41 / 25) ^ 2 * h a.1 ^ 2) ^ 2 ≤ n * ((4 * L + 1) / 500) := by
  have h1 : ∀ i : Fin L, ∑ _b : Bool × Fin m, ((41 / 25 : ℝ) ^ 2 * h i ^ 2) ^ 2 ≤
      n * ((4 * L + 1) * (2 / 1125)) * (1 / ((i : ℝ) + 1) ^ 4) := by
    intro i
    have hL : 0 < L := i.pos
    have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0 hL
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have h2 : h i ^ 2 ≤ (4 * L + 1) * (1 / (64 * ((i : ℝ) + 1) ^ 2)) := by
      refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m)
      rw [hh i]
      calc n * (1 / (64 * ((i : ℝ) + 1) ^ 2)) ≤
            (4 * L + 1) * (2 * m) * (1 / (64 * ((i : ℝ) + 1) ^ 2)) := by
            gcongr
            exact hm hL
        _ = _ := by ring
    rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    push_cast
    calc 2 * (m : ℝ) * ((41 / 25) ^ 2 * h i ^ 2) ^ 2 =
          (41 / 25) ^ 4 * (2 * m * h i ^ 2) * h i ^ 2 := by ring
      _ = (41 / 25) ^ 4 * (n * (1 / (64 * ((i : ℝ) + 1) ^ 2))) * h i ^ 2 := by rw [hh i]
      _ ≤ (41 / 25) ^ 4 * (n * (1 / (64 * ((i : ℝ) + 1) ^ 2))) *
          ((4 * L + 1) * (1 / (64 * ((i : ℝ) + 1) ^ 2))) := by gcongr
      _ = ((41 / 25) ^ 4 / 4096) * (n * (4 * L + 1) * (1 / ((i : ℝ) + 1) ^ 4)) := by
          generalize (i : ℝ) + 1 = x
          ring
      _ ≤ (2 / 1125) * (n * (4 * L + 1) * (1 / ((i : ℝ) + 1) ^ 4)) := by
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← mul_sum, Fin.sum_univ_eq_sum_range fun i => 1 / ((i : ℝ) + 1) ^ 4]
  calc _ ≤ n * ((4 * L + 1) * (2 / 1125)) * (9 / 8) := by
        gcongr
        exact sum_fourth L
    _ = _ := by ring

end Hop

/-! ### Words of hops applied to the first basis vector -/

section Support

variable {h : Fin L → ℝ}

/-- One hop moves the support by at most one step. -/
theorem hop_next (a : Fin L × Bool × Fin m) {v : Fin (L + 1) ⊕ Fin N → ℝ} {r : ℕ}
    (hv : ∀ j : Fin (L + 1), r < j → v (.inl j) = 0) {j : Fin (L + 1)} (hj : r < j) :
    (hop h a *ᵥ v) (.inl j) = if (a.1 : ℕ) = r ∧ (j : ℕ) = r + 1 then
      h a.1 * hopSign a.2.1 * v (.inl a.1.castSucc) else 0 := by
  rw [hop, two_mulVec]
  have e1 : ((.inl j : Fin (L + 1) ⊕ Fin N) = .inl a.1.castSucc) ↔ (j : ℕ) = a.1 := by
    rw [Sum.inl.injEq, Fin.ext_iff, Fin.val_castSucc]
  have e2 : ((.inl j : Fin (L + 1) ⊕ Fin N) = .inl a.1.succ) ↔ (j : ℕ) = a.1 + 1 := by
    rw [Sum.inl.injEq, Fin.ext_iff, Fin.val_succ]
  simp only [e1, e2]
  have hs : r < a.1 + 1 → v (.inl a.1.succ) = 0 := fun h => hv _ (by simpa using h)
  have hc : r < a.1 → v (.inl a.1.castSucc) = 0 := fun h => hv _ (by simpa using h)
  by_cases h1 : r < a.1
  · rw [hs (by omega), hc h1, ite_eq_right (by omega : ¬ ((a.1 : ℕ) = r ∧ (j : ℕ) = r + 1))]
    ring
  · rw [ite_eq_right (by omega : ¬ (j : ℕ) = a.1)]
    by_cases h2 : (j : ℕ) = a.1 + 1
    · rw [ite_eq_left h2, ite_eq_left (by omega : (a.1 : ℕ) = r ∧ (j : ℕ) = r + 1),
        hs (by omega)]
      ring
    · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ ((a.1 : ℕ) = r ∧ (j : ℕ) = r + 1))]
      ring

theorem hop_inr (a : Fin L × Bool × Fin m) (v : Fin (L + 1) ⊕ Fin N → ℝ) (r : Fin N) :
    (hop h a *ᵥ v) (.inr r) = 0 := by
  rw [hop, two_mulVec]
  simp

/-- The start vector. -/
def start (L N : ℕ) : Fin (L + 1) ⊕ Fin N → ℝ := Pi.single (.inl 0) 1

theorem start_dot : start L N ⬝ᵥ start L N = 1 := by
  simp [start]

theorem run_hop_inr (r : ℕ) (t : Fin r → Fin L × Bool × Fin m) (j : Fin N) :
    run (hop h) r t (start L N) (.inr j) = 0 := by
  cases r with
  | zero => simp [run, start]
  | succ r => exact hop_inr _ _ _

theorem run_hop_zero (r : ℕ) (t : Fin r → Fin L × Bool × Fin m) (j : Fin (L + 1)) (hj : r < j) :
    run (hop h) r t (start L N) (.inl j) = 0 := by
  induction r generalizing j with
  | zero =>
    have : j ≠ 0 := fun h => by simp [h] at hj
    simp [run, start, this]
  | succ r ih =>
    rw [run, hop_next _ (ih _) (by omega), ite_eq_right (by omega)]

/-- The last coordinate that is reached. -/
theorem run_hop_succ (r : ℕ) (hr : r < L) (t : Fin (r + 1) → Fin L × Bool × Fin m) :
    run (hop h) (r + 1) t (start L N) (.inl ⟨r + 1, by omega⟩) =
      if (t (Fin.last r)).1 = ⟨r, hr⟩ then h ⟨r, hr⟩ * hopSign (t (Fin.last r)).2.1 *
        run (hop h) r (fun i => t i.castSucc) (start L N) (.inl ⟨r, by omega⟩) else 0 := by
  rw [run, hop_next _ (run_hop_zero r _) (Nat.lt_succ_self r)]
  by_cases h1 : (t (Fin.last r)).1 = ⟨r, hr⟩
  · rw [ite_eq_left ⟨by rw [h1], rfl⟩, ite_eq_left h1, h1]
    rfl
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (Fin.ext h2.1)]

theorem run_hop_order (r : ℕ) (hr : r ≤ L) (t : Fin r → Fin L × Bool × Fin m)
    (ht : run (hop h) r t (start L N) (.inl ⟨r, by omega⟩) ≠ 0) (p : Fin r) :
    ((t p).1 : ℕ) = p := by
  induction r with
  | zero => exact p.elim0
  | succ r ih =>
    rw [run_hop_succ r hr] at ht
    split_ifs at ht with h1
    · refine Fin.lastCases ?_ (fun p => ?_) p
      · rw [h1]
        rfl
      · exact ih (by omega) _ (right_ne_zero_of_mul ht) p
    · exact absurd rfl ht

theorem run_hop_injective (r : ℕ) (hr : r ≤ L) (t : Fin r → Fin L × Bool × Fin m)
    (ht : ¬ Function.Injective t) :
    run (hop h) r t (start L N) (.inl ⟨r, by omega⟩) = 0 := by
  by_contra h1
  refine ht fun p q hpq => Fin.ext ?_
  rw [← run_hop_order r hr t h1 p, ← run_hop_order r hr t h1 q, hpq]

theorem sum_run_hop {n : ℝ}
    (hh : ∀ i, 2 * (m : ℝ) * h i ^ 2 = n * (1 / (64 * ((i : ℝ) + 1) ^ 2))) (r : ℕ) (hr : r ≤ L) :
    (∑ t : Fin r → Fin L × Bool × Fin m,
      run (hop h) r t (start L N) (.inl ⟨r, by omega⟩) ^ 2) * (100 ^ r * (r.factorial : ℝ) ^ 2) =
        n ^ r := by
  induction r with
  | zero => simp [run, start]
  | succ r ih =>
    have ih := ih (by omega)
    rw [sum_snoc]
    simp only [run_hop_succ r hr, Fin.snoc_last, Fin.snoc_castSucc]
    have h1 : ∀ t : Fin r → Fin L × Bool × Fin m, ∑ a : Fin L × Bool × Fin m,
        (if a.1 = ⟨r, hr⟩ then h ⟨r, hr⟩ * hopSign a.2.1 *
          run (hop h) r t (start L N) (.inl ⟨r, by omega⟩) else 0) ^ 2 =
        n * (1 / (100 * ((r : ℝ) + 1) ^ 2)) *
          run (hop h) r t (start L N) (.inl ⟨r, by omega⟩) ^ 2 := by
      intro t
      rw [Fintype.sum_prod_type, sum_eq_single (⟨r, hr⟩ : Fin L)
        (fun i _ hi => sum_eq_zero fun b _ => by simp [hi]) (by simp)]
      simp only [ite_true, mul_pow, hopSign_sq, sum_const, card_univ, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      have h2 := hh ⟨r, hr⟩
      have h3 : (1 : ℝ) / (100 * ((r : ℝ) + 1) ^ 2) =
          16 / 25 * (1 / (64 * ((r : ℝ) + 1) ^ 2)) := by
        field_simp
        norm_num
      rw [h3]
      push_cast
      linear_combination
        16 / 25 * run (hop h) r t (start L N) (.inl ⟨r, by omega⟩) ^ 2 * h2
    rw [sum_congr rfl fun t _ => h1 t, ← mul_sum, pow_succ n, ← ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

end Support

end AutoMath.WeakVarAllK
