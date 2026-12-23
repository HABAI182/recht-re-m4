module

public import AutoMath.WeakVarAllK.Urn

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Exact averages of the path products

For signs `σ` with sum `D ∈ {0, 1}` the averages of `pth a b m` times a product of `2 j` fresh signs
(`tabA`), and of `pth a b m` times `σ_m` and `2 j + 1` fresh signs (`tabC`), obey a linear recursion
in `m`. The starting values are the averages `E_l` of products of `l` distinct signs, and
`(M + D - 1 - 2 j) E_{2 j + 2} = - (2 j + 1) E_{2 j}`.
-/

@[expose] public section

open Finset

namespace AutoMath.WeakVarAllK

/-- Exchanging two positions. -/
theorem avg_swap {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n] {p q : ℕ} (hp : p < n)
    (hq : q < n) {G : (ℕ → α) → ℝ}
    (hG : ∀ w w' : ℕ → α, (∀ i < n, i ≠ p → i ≠ q → w i = w' i) → G w = G w') (φ : α → ℝ) :
    avg n (fun w => G w * φ (w p)) = avg n (fun w => G w * φ (w q)) := by
  refine avg_comp (Equiv.swap ⟨p, hp⟩ ⟨q, hq⟩) fun e => ?_
  congr 1
  · refine hG _ _ fun i hi h1 h2 => ?_
    rw [ord_of_lt _ hi, ord_of_lt _ hi, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => h1 (Fin.mk.inj h)
    · exact fun h => h2 (Fin.mk.inj h)
  · rw [ord_of_lt _ hp, ord_of_lt _ hq, Equiv.trans_apply, Equiv.swap_apply_left]

variable {β : Type*} (σ : β → ℝ)

/-- The product of `l` consecutive signs from position `p` on. -/
def fr (l p : ℕ) (w : ℕ → β) : ℝ := ∏ i ∈ range l, σ (w (p + i))

theorem fr_succ (l p : ℕ) (w : ℕ → β) : fr σ (l + 1) p w = fr σ l p w * σ (w (p + l)) :=
  prod_range_succ _ _

theorem fr_succ' (l p : ℕ) (w : ℕ → β) : fr σ (l + 1) p w = σ (w p) * fr σ l (p + 1) w := by
  rw [fr, prod_range_succ', mul_comm, fr, add_zero]
  congr 1
  exact prod_congr rfl fun i _ => by rw [Nat.add_right_comm, Nat.add_assoc]

variable [Fintype β] [DecidableEq β] {M : ℕ} [NeZero M]

/-- The block of fresh signs can be moved by one position. -/
theorem avg_fr_shift {m l : ℕ} (h : m + 1 + l < M) {F : (ℕ → β) → ℝ} (hF : DepOn (m + 1) F) :
    avg M (fun w => F w * fr σ l (m + 2) w) = avg M (fun w => F w * fr σ l (m + 1) w) := by
  rcases l with _ | l
  · simp [fr]
  · have h1 := avg_swap (n := M) (p := m + 2 + l) (q := m + 1) (by omega) (by omega)
      (G := fun w => F w * fr σ l (m + 2) w) (fun w w' hw => by
        have e1 : F w = F w' := hF w w' fun i hi => hw i (by omega) (by omega) (by omega)
        have e2 : fr σ l (m + 2) w = fr σ l (m + 2) w' := prod_congr rfl fun i hi => by
          have := mem_range.mp hi
          rw [hw _ (by omega) (by omega) (by omega)]
        simp only [e1, e2]) σ
    simp only [fr_succ, mul_assoc] at h1 ⊢
    rw [h1]
    refine avg_congr fun e => ?_
    have h2 := fr_succ σ l (m + 1) (ord e)
    rw [fr_succ'] at h2
    linear_combination (F (ord e)) * h2

/-- See the header. -/
noncomputable def tabA (M : ℕ) [NeZero M] (a b : ℝ) (m j : ℕ) : ℝ :=
  avg M (fun w => pth σ a b m w * fr σ (2 * j) (m + 1) w)

/-- See the header. -/
noncomputable def tabC (M : ℕ) [NeZero M] (a b : ℝ) (m j : ℕ) : ℝ :=
  avg M (fun w => pth σ a b m w * σ (w m) * fr σ (2 * j + 1) (m + 1) w)

theorem tabA_zero_right (a b : ℝ) (m : ℕ) : tabA σ M a b m 0 = avg M (pth σ a b m) := by
  simp [tabA, fr]

variable {σ} (hσ : ∀ b, σ b = 1 ∨ σ b = -1)

omit [DecidableEq β] [NeZero M] [Fintype β] in
theorem depOn_sign (m : ℕ) : DepOn (m + 1) fun w : ℕ → β => σ (w m) :=
  fun w w' h => by simp only [h m m.lt_succ_self]

omit hσ in
theorem tabA_succ (a b : ℝ) {m j : ℕ} (h : m + 2 + 2 * j ≤ M) :
    tabA σ M a b (m + 1) j = a * tabA σ M a b m j + b * tabC σ M a b m j := by
  rw [tabA, tabA, tabC, ← avg_fr_shift σ (by omega) (pth_depOn σ a b m), ← avg_mul_left,
    ← avg_mul_left, ← avg_add]
  refine avg_congr fun e => ?_
  rw [pth_succ, fr_succ']
  ring

include hσ in
theorem tabC_succ (a b : ℝ) {m j : ℕ} (h : m + 3 + 2 * j ≤ M) :
    tabC σ M a b (m + 1) j = a * tabA σ M a b m (j + 1) + b * tabC σ M a b m j := by
  rw [tabA, tabC, tabC, ← avg_fr_shift σ (by omega) ((pth_depOn σ a b m).mul (depOn_sign m)),
    ← avg_mul_left, ← avg_mul_left, ← avg_add]
  refine avg_congr fun e => ?_
  rw [pth_succ, show 2 * (j + 1) = 2 * j + 1 + 1 by ring, fr_succ' σ (2 * j + 1) (m + 1)]
  linear_combination (b * pth σ a b m (ord e) * σ (ord e m) *
    fr σ (2 * j + 1) (m + 2) (ord e)) * sign_mul_self hσ (ord e (m + 1))

/-- The average of a product of `l` distinct signs. -/
noncomputable def El (σ : β → ℝ) (M : ℕ) [NeZero M] (l : ℕ) : ℝ := avg M (fr σ l 0)

include hσ in
theorem El_step {l : ℕ} (h : l + 1 < M) :
    ((M : ℝ) - (l + 1)) * El σ M (l + 2) = (∑ b, σ b) * El σ M (l + 1) - (l + 1) * El σ M l := by
  have hd : DepOn (l + 1) (fr σ (l + 1) 0) := fun w w' hw => prod_congr rfl fun i hi => by
    rw [hw _ (by have := mem_range.mp hi; omega)]
  have h1 := avg_fresh (n := M) h hd σ
  have hrot : ∀ w : ℕ → β, fr σ (l + 1) 0 (fun i => w (rotFun (l + 1) i)) = fr σ (l + 1) 0 w :=
    fun w => by
      simp only [fr, zero_add]
      exact prod_nbij (rotFun (l + 1)) (rot_bij l).1 (rot_bij l).2.1 (rot_bij l).2.2
        fun _ _ => rfl
  have h2 : ∀ i ≤ l, avg M (fun w => fr σ (l + 1) 0 w * σ (w i)) =
      avg M (fun w => fr σ (l + 1) 0 w * σ (w 0)) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← ih (by omega)]
      refine (avg_rot (l := l + 1) (by omega) (hd.mul (G := fun w => σ (w i))
        fun w w' h => by simp only [h i (by omega)]) fun w => ?_).symm
      dsimp only
      rw [hrot, show rotFun (l + 1) i = i + 1 by rw [rotFun, ite_eq_left (by omega)]]
  have h3 : avg M (fun w => fr σ (l + 1) 0 w * σ (w l)) = El σ M l := by
    refine avg_congr fun e => ?_
    rw [fr_succ, zero_add, mul_assoc, sign_mul_self hσ, mul_one]
  have h4 : avg M (fun w => fr σ (l + 1) 0 w * rest σ (l + 1) w) =
      (∑ b, σ b) * El σ M (l + 1) - (l + 1) * El σ M l := by
    have h5 : ∑ i ∈ range (l + 1), avg M (fun w => fr σ (l + 1) 0 w * σ (w i)) =
        (l + 1) * El σ M l := by
      rw [sum_congr rfl fun i hi => (h2 i (by have := mem_range.mp hi; omega)).trans
        ((h2 l le_rfl).symm.trans h3), sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    rw [← h5, El, ← avg_mul_left, ← avg_sum, ← avg_sub]
    refine avg_congr fun e => ?_
    rw [rest, ← mul_sum]
    ring
  have h6 : El σ M (l + 2) = avg M (fun w => fr σ (l + 1) 0 w * σ (w (l + 1))) :=
    avg_congr fun e => by rw [fr_succ σ (l + 1), zero_add]
  rw [← h4, ← h1, h6]
  push_cast
  ring

omit hσ in
theorem El_zero (hM : Fintype.card β = M) : El σ M 0 = 1 := by
  have : fr σ 0 0 = fun _ => 1 := by
    funext w
    simp [fr]
  rw [El, this, avg_const hM]

include hσ in
/-- The recursion for products of an even number of signs. -/
theorem El_even (hM : Fintype.card β = M) {D : ℕ} (hD : ∑ b, σ b = D) (hD1 : D ≤ 1) :
    ∀ j : ℕ, 2 * j + 1 < M →
      ((M : ℝ) + D - 1 - 2 * j) * El σ M (2 * j + 2) = -((2 * j + 1) * El σ M (2 * j)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hD1 with rfl | rfl
  · intro j hj
    have := El_step hσ hj
    rw [hD] at this
    push_cast at this ⊢
    linear_combination this
  · have h0 : ((M : ℝ) - 0) * El σ M 1 = El σ M 0 := by
      have h1 := avg_fresh (n := M) (r := 0) (NeZero.pos M) (F := fun _ => 1) (fun _ _ _ => rfl) σ
      have e1 : El σ M 1 = avg M (fun w => 1 * σ (w 0)) :=
        avg_congr fun e => by simp [fr]
      rw [e1, El_zero hM, ← Nat.cast_zero, h1]
      simp [rest, hD, avg_const hM]
    have key : ∀ j : ℕ, 2 * j + 1 < M →
        ((M : ℝ) - 2 * j) * El σ M (2 * j + 1) = (2 * j + 1) * El σ M (2 * j) ∧
          El σ M (2 * j + 2) = -El σ M (2 * j + 1) := by
      intro j hj
      have hj' : (0 : ℝ) < M - (2 * j + 1) := by
        rw [sub_pos]
        exact_mod_cast hj
      have h1 : ((M : ℝ) - 2 * j) * El σ M (2 * j + 1) = (2 * j + 1) * El σ M (2 * j) := by
        induction j with
        | zero => simpa using h0
        | succ j ih =>
          have hj2 : (0 : ℝ) < M - (2 * j + 1) := by
            push_cast at hj'
            linarith
          have h2 := ih (by omega) hj2
          have h3 := El_step (M := M) hσ (l := 2 * j) (by omega)
          have h4 := El_step (M := M) hσ (l := 2 * j + 1) (by omega)
          rw [hD] at h3 h4
          push_cast at h3 h4 ⊢
          have h5 : El σ M (2 * j + 2) = -El σ M (2 * j + 1) :=
            mul_left_cancel₀ hj2.ne' (by linear_combination h3 + h2)
          rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring, show 2 * (j + 1) = 2 * j + 2 by ring]
          linear_combination h4 - (2 * j + 2) * h5
      refine ⟨h1, mul_left_cancel₀ hj'.ne' ?_⟩
      have h3 := El_step hσ hj
      rw [hD] at h3
      push_cast at h3 ⊢
      linear_combination h3 + h1
    intro j hj
    obtain ⟨h1, h2⟩ := key j hj
    rw [h2]
    push_cast
    linear_combination -h1

omit hσ in
theorem tabA_zero_left (a b : ℝ) (j : ℕ) : tabA σ M a b 0 j = El σ M (2 * j) := by
  have h1 := avg_shift (n := M) 1 (fr σ (2 * j) 0)
  rw [El, ← h1]
  refine avg_congr fun e => ?_
  simp only [pth, prod_range_zero, one_mul, fr]
  exact prod_congr rfl fun i _ => by rw [zero_add, zero_add, Nat.add_comm]

omit hσ in
theorem tabC_zero_left (a b : ℝ) (j : ℕ) : tabC σ M a b 0 j = El σ M (2 * j + 2) :=
  avg_congr fun e => by
    have h := fr_succ' σ (2 * j + 1) 0 (ord e)
    simp only [pth, prod_range_zero, one_mul]
    exact h.symm

end AutoMath.WeakVarAllK
