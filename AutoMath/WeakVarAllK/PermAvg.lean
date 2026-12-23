module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.Tactic.LinearCombination

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Averages over all orders of the labels

`avg n f` is the average of `f w` over all enumerations `w 0, w 1, …, w (n - 1)` of a type `α` with
`n` elements, extended periodically. A permutation of the positions does not change the average.
Consequently, if `F` depends only on the first `r` letters, then
`(n - r) avg (F φ(w r)) = avg (F (∑ a, φ a - ∑ i < r, φ (w i)))`.
The sum over injective tuples is a multiple of the average.
-/

@[expose] public section

open Finset

namespace AutoMath.WeakVarAllK

variable {α : Type*} {n : ℕ} [NeZero n]

/-- The periodic extension of an enumeration. -/
def ord (e : Fin n ≃ α) (i : ℕ) : α := e (Fin.ofNat n i)

/-- `F` depends only on the first `r` letters. -/
def DepOn (r : ℕ) (F : (ℕ → α) → ℝ) : Prop :=
  ∀ w w' : ℕ → α, (∀ i < r, w i = w' i) → F w = F w'

theorem DepOn.mono {r s : ℕ} (h : r ≤ s) {F : (ℕ → α) → ℝ} (hF : DepOn r F) : DepOn s F :=
  fun w w' hw => hF w w' fun i hi => hw i (hi.trans_le h)

theorem DepOn.mul {r : ℕ} {F G : (ℕ → α) → ℝ} (hF : DepOn r F) (hG : DepOn r G) :
    DepOn r fun w => F w * G w := fun w w' hw => by simp only [hF w w' hw, hG w w' hw]

theorem ord_of_lt (e : Fin n ≃ α) {i : ℕ} (hi : i < n) : ord e i = e ⟨i, hi⟩ := by
  simp only [ord]
  congr 1
  ext
  simp [Nat.mod_eq_of_lt hi]

theorem ord_ne (e : Fin n ≃ α) {i j : ℕ} (hi : i < n) (hj : j < n) (h : i ≠ j) :
    ord e i ≠ ord e j := by
  rw [ord_of_lt e hi, ord_of_lt e hj]
  exact fun h' => h (by simpa using e.injective h')

section

variable [Fintype α]

theorem sum_ord (e : Fin n ≃ α) (φ : α → ℝ) : ∑ i ∈ range n, φ (ord e i) = ∑ a, φ a := by
  rw [← e.sum_comp, ← Fin.sum_univ_eq_sum_range (fun i => φ (ord e i))]
  exact sum_congr rfl fun i _ => by rw [ord_of_lt e i.2]

/-- The sum of `φ` over the letters that are not among the first `r`. -/
noncomputable def rest (φ : α → ℝ) (r : ℕ) (w : ℕ → α) : ℝ := ∑ a, φ a - ∑ i ∈ range r, φ (w i)

theorem rest_depOn (φ : α → ℝ) (r : ℕ) : DepOn r (rest φ r) := fun w w' hw => by
  have h : ∑ i ∈ range r, φ (w i) = ∑ i ∈ range r, φ (w' i) :=
    sum_congr rfl fun i hi => by rw [hw i (mem_range.mp hi)]
  rw [rest, rest, h]

theorem rest_succ (φ : α → ℝ) (r : ℕ) (w : ℕ → α) : rest φ (r + 1) w = rest φ r w - φ (w r) := by
  simp only [rest, sum_range_succ]
  ring

end

variable [Fintype α] [DecidableEq α]

/-- The average of `f` over all enumerations. -/
noncomputable def avg (n : ℕ) [NeZero n] (f : (ℕ → α) → ℝ) : ℝ :=
  (Fintype.card (Fin n ≃ α) : ℝ)⁻¹ * ∑ e : Fin n ≃ α, f (ord e)

theorem avg_add (f g : (ℕ → α) → ℝ) : avg n (fun w => f w + g w) = avg n f + avg n g := by
  simp only [avg, sum_add_distrib, mul_add]

theorem avg_sub (f g : (ℕ → α) → ℝ) : avg n (fun w => f w - g w) = avg n f - avg n g := by
  simp only [avg, sum_sub_distrib, mul_sub]

theorem avg_mul_left (c : ℝ) (f : (ℕ → α) → ℝ) : avg n (fun w => c * f w) = c * avg n f := by
  simp only [avg, ← mul_sum, mul_left_comm]

theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → (ℕ → α) → ℝ) :
    avg n (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, avg n (f i) := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem avg_mono {f g : (ℕ → α) → ℝ} (h : ∀ e : Fin n ≃ α, f (ord e) ≤ g (ord e)) :
    avg n f ≤ avg n g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => h e) (by positivity)

theorem avg_congr {f g : (ℕ → α) → ℝ} (h : ∀ e : Fin n ≃ α, f (ord e) = g (ord e)) :
    avg n f = avg n g := by
  simp only [avg, h]

theorem avg_const (hα : Fintype.card α = n) (c : ℝ) : avg (α := α) n (fun _ => c) = c := by
  have : Nonempty (Fin n ≃ α) := ⟨(Fintype.equivFinOfCardEq hα).symm⟩
  have h : (Fintype.card (Fin n ≃ α) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, h]

/-- A permutation of the positions does not change the average. -/
theorem avg_comp (τ : Equiv.Perm (Fin n)) {f g : (ℕ → α) → ℝ}
    (h : ∀ e : Fin n ≃ α, f (ord (τ.trans e)) = g (ord e)) : avg n f = avg n g := by
  simp only [avg, ← h]
  congr 1
  exact ((Equiv.equivCongr τ.symm (Equiv.refl α)).sum_comp fun e => f (ord e)).symm

theorem avg_shift (p : ℕ) (f : (ℕ → α) → ℝ) : avg n (fun w => f fun i => w (i + p)) = avg n f := by
  refine (avg_comp (Equiv.addRight (Fin.ofNat n p)) fun e => ?_).symm
  congr 1
  funext i
  simp only [ord, Equiv.trans_apply, Equiv.coe_addRight]
  congr 1
  ext
  simp [Fin.val_add]

/-- All fresh positions are equivalent. -/
theorem avg_fresh_eq {r j : ℕ} (hr : r ≤ j) (hj : j < n) {F : (ℕ → α) → ℝ} (hF : DepOn r F)
    (φ : α → ℝ) : avg n (fun w => F w * φ (w j)) = avg n (fun w => F w * φ (w r)) := by
  refine avg_comp (Equiv.swap ⟨r, hr.trans_lt hj⟩ ⟨j, hj⟩) fun e => ?_
  congr 1
  · refine hF _ _ fun i hi => ?_
    have hin : i < n := hi.trans (hr.trans_lt hj)
    rw [ord_of_lt _ hin, ord_of_lt _ hin, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => hi.ne (Fin.mk.inj h)
    · exact fun h => (hi.trans_le hr).ne (Fin.mk.inj h)
  · rw [ord_of_lt _ hj, ord_of_lt _ (hr.trans_lt hj), Equiv.trans_apply, Equiv.swap_apply_right]

/-- The average over a fresh letter. -/
theorem avg_fresh {r : ℕ} (hr : r < n) {F : (ℕ → α) → ℝ} (hF : DepOn r F) (φ : α → ℝ) :
    ((n : ℝ) - r) * avg n (fun w => F w * φ (w r)) = avg n (fun w => F w * rest φ r w) := by
  have h1 : ∑ j ∈ Ico r n, avg n (fun w => F w * φ (w j)) =
      ((n : ℝ) - r) * avg n (fun w => F w * φ (w r)) := by
    rw [sum_congr rfl fun j hj => avg_fresh_eq (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 hF φ, sum_const,
      Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hr.le]
  rw [← h1, ← avg_sum]
  refine avg_congr fun e => ?_
  rw [← mul_sum, rest, ← sum_ord e φ, ← sum_range_add_sum_Ico _ hr.le, add_sub_cancel_left]

/-- The average over two fresh letters. -/
theorem avg_fresh_two {r : ℕ} (hr : r + 1 < n) {F : (ℕ → α) → ℝ} (hF : DepOn r F) (φ : α → ℝ) :
    ((n : ℝ) - r) * ((n : ℝ) - r - 1) * avg n (fun w => F w * φ (w r) * φ (w (r + 1))) =
      avg n (fun w => F w * (rest φ r w ^ 2 - rest (fun a => φ a ^ 2) r w)) := by
  have hG : DepOn (r + 1) fun w => F w * φ (w r) :=
    (hF.mono r.le_succ).mul fun w w' hw => by rw [hw r r.lt_succ_self]
  have h1 := avg_fresh (Nat.lt_of_succ_lt hr) (hF.mul (rest_depOn φ r)) φ
  have h2 := avg_fresh (Nat.lt_of_succ_lt hr) hF fun a => φ a ^ 2
  have h3 := avg_fresh hr hG φ
  push_cast at h3
  have h4 : avg n (fun w => F w * φ (w r) * rest φ (r + 1) w) =
      avg n (fun w => F w * rest φ r w * φ (w r)) - avg n (fun w => F w * φ (w r) ^ 2) := by
    rw [← avg_sub]
    refine avg_congr fun e => ?_
    rw [rest_succ]
    ring
  have h5 : avg n (fun w => F w * (rest φ r w ^ 2 - rest (fun a => φ a ^ 2) r w)) =
      avg n (fun w => F w * rest φ r w * rest φ r w) -
        avg n (fun w => F w * rest (fun a => φ a ^ 2) r w) := by
    rw [← avg_sub]
    exact avg_congr fun e => by ring
  rw [h5, ← h1, ← h2]
  linear_combination ((n : ℝ) - r) * h3 + ((n : ℝ) - r) * h4

/-- The cyclic rotation of the first `l` positions. -/
def rotFun (l i : ℕ) : ℕ := if i + 1 < l then i + 1 else if i + 1 = l then 0 else i

theorem avg_rot {l : ℕ} (hl : l ≤ n) {f g : (ℕ → α) → ℝ} (hf : DepOn l f)
    (h : ∀ w, f (fun i => w (rotFun l i)) = g w) : avg n f = avg n g := by
  have h1 : ∀ i < n, rotFun l i < n := by
    intro i hi
    unfold rotFun
    split_ifs <;> omega
  have h2 : Function.Injective fun i : Fin n => (⟨rotFun l i, h1 i i.2⟩ : Fin n) := by
    intro i j hij
    have := Fin.mk.inj hij
    unfold rotFun at this
    ext
    split_ifs at this <;> omega
  refine avg_comp (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h2)) fun e => ?_
  rw [← h]
  refine hf _ _ fun i hi => ?_
  rw [ord_of_lt _ (hi.trans_le hl), ord_of_lt _ (h1 i (hi.trans_le hl))]
  rfl

/-- The sum over injective tuples as an average. -/
theorem sum_injective (hα : Fintype.card α = n) {r : ℕ} (hr : r ≤ n) (f : (Fin r → α) → ℝ) :
    ∑ t : Fin r → α with Function.Injective t, f t =
      n.descFactorial r * avg n (fun w => f fun i => w i) := by
  have hne : Nonempty (Fin n ≃ α) := ⟨(Fintype.equivFinOfCardEq hα).symm⟩
  let res : (Fin n ≃ α) → Fin r → α := fun e i => ord e i
  have hres : ∀ e, Function.Injective (res e) := fun e i j hij => by
    by_contra h
    exact ord_ne e (i.2.trans_le hr) (j.2.trans_le hr) (fun h' => h (Fin.ext h')) hij
  let c : (Fin r → α) → ℕ := fun t => #{e | res e = t}
  have hc : ∀ t t', Function.Injective t → Function.Injective t' → c t ≤ c t' := by
    intro t t' ht ht'
    obtain ⟨σ, hσ⟩ := (Equiv.Perm.isMultiplyPretransitive α r).exists_smul_eq ⟨t, ht⟩ ⟨t', ht'⟩
    refine card_le_card_of_injOn (fun e => e.trans σ) (fun e he => ?_)
      fun e _ e' _ h => Equiv.ext fun x => σ.injective (DFunLike.congr_fun h x)
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he ⊢
    funext i
    have h3 : σ (t i) = t' i := DFunLike.congr_fun hσ i
    change σ (res e i) = t' i
    rw [he, h3]
  obtain ⟨t₀, ht₀⟩ : ∃ t : Fin r → α, Function.Injective t := ⟨_, hres hne.some⟩
  have key : ∀ g : (Fin r → α) → ℝ, ∑ e, g (res e) =
      c t₀ * ∑ t : Fin r → α with Function.Injective t, g t := by
    intro g
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.filter Function.Injective) (g := res)
      fun e _ => mem_filter.mpr ⟨mem_univ _, hres e⟩, mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have ht' := (mem_filter.mp ht).2
    rw [sum_congr rfl fun e he => by rw [(mem_filter.mp he).2], sum_const, nsmul_eq_mul,
      ← (hc t t₀ ht' ht₀).antisymm (hc t₀ t ht₀ ht')]
  have hcard : (#(univ.filter fun t : Fin r → α => Function.Injective t) : ℝ) =
      n.descFactorial r := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin, hα]
  have h1 := key fun _ => 1
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, hcard, card_univ] at h1
  have h2 : (Fintype.card (Fin n ≃ α) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h3 : ∑ e : Fin n ≃ α, f (res e) =
      Fintype.card (Fin n ≃ α) * avg n (fun w => f fun i => w i) := by
    rw [avg, mul_inv_cancel_left₀ h2]
  rw [key, h1] at h3
  have h4 : (c t₀ : ℝ) ≠ 0 := fun h => h2 (by rw [h1, h, zero_mul])
  exact mul_left_cancel₀ h4 (by rw [h3, mul_assoc])

end AutoMath.WeakVarAllK
