module

public import AutoMath.WeakVarAllK.Probe

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The second-order criterion

Let `B b` be `M = n - 2` positive semidefinite matrices on `V` and let `v₀` be a unit vector. Write
`s_r` for the average of `‖B … B v₀‖²` over all words of length `r` in the `n` matrices consisting
of the `B b` and two zero matrices, and `s⁰_r`, `m⁰_r` for the averages of `‖B … B v₀‖²` and
`⟨v₀, B … B v₀⟩` over words of distinct `B b`. If the form of the `k`-fold average is less than `1`
and `∑ r < k, ((n - 1 - r) s⁰_r - (n - 1) s_r) > 2 ∑ r < k, (k - 1 - r) m⁰_r`, then the second
Recht–Ré inequality fails for `n` matrices and words of length `k`.
-/

@[expose] public section

open Matrix Finset

namespace AutoMath.WeakVarAllK

open AutoMath.WeakVarK2 (WeakVarHolds)
open AutoMath.WeakVarSmallBand (run iid)

variable {β ι : Type*} [Fintype ι] (B : β → Matrix ι ι ℝ) (v₀ : ι → ℝ)

/-- The matrices `B b` together with two zero matrices. -/
def ext0 : Bool ⊕ β → Matrix ι ι ℝ
  | .inl _ => 0
  | .inr b => B b

/-- The indicator of a probe if `ς = 1`, and its sign if `ς = -1`. -/
def mark (ς : ℝ) : Bool ⊕ β → ℝ
  | .inl s => if s then 1 else ς
  | .inr _ => 0

/-- Splitting at the last probe. -/
theorem st_split (w : ℕ → Bool ⊕ β) (ς : ℝ) (k : ℕ) (g : (ι → ℝ) → ℝ) (h0 : g 0 = 0)
    (hg : ∀ v, g (-v) = ς * g v) :
    g (st B v₀ 0 w k).2 = ∑ p ∈ range k,
      mark ς (w p) * g (seqRun (ext0 B) (fun i => w (i + (p + 1))) v₀ (k - 1 - p)) := by
  induction k generalizing g with
  | zero => simp [st, h0]
  | succ k ih =>
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, seqRun]
    have h1 : ∀ p ∈ range k, seqRun (ext0 B) (fun i => w (i + (p + 1))) v₀ (k - p) =
        ext0 B (w k) *ᵥ seqRun (ext0 B) (fun i => w (i + (p + 1))) v₀ (k - 1 - p) := by
      intro p hp
      have hp := mem_range.mp hp
      obtain ⟨j, hj⟩ : ∃ j, k = j + (p + 1) := ⟨k - (p + 1), by omega⟩
      rw [show k - p = (k - 1 - p) + 1 by omega, seqRun, show k - 1 - p + (p + 1) = k by omega]
    rw [sum_congr rfl fun p hp => by rw [h1 p hp]]
    simp only [st]
    rcases w k with s | b
    · have h2 : ∀ v : ι → ℝ, ext0 B (.inl s) *ᵥ v = 0 := fun v => zero_mulVec v
      simp only [h2, h0, mul_zero, sum_const_zero, zero_add, zero_mul, add_zero, mul_one, mark]
      cases s
      · simp [sgn, hg]
      · simp [sgn]
    · rw [ih (fun v => g (B b *ᵥ v)) (by simp [h0]) fun v => by rw [mulVec_neg, hg]]
      simp [mark, ext0]

theorem seqRun_congr {α : Type*} (A : α → Matrix ι ι ℝ) {w w' : ℕ → α} {r : ℕ}
    (h : ∀ i < r, w i = w' i) (v : ι → ℝ) : seqRun A w v r = seqRun A w' v r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [seqRun, seqRun, h r r.lt_succ_self, ih fun i hi => h i (hi.trans r.lt_succ_self)]

theorem seqRun_probe_zero (w : ℕ → Bool ⊕ β) {r i : ℕ} (hi : i < r) {s : Bool}
    (h : w i = .inl s) (v : ι → ℝ) : seqRun (ext0 B) w v r = 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [seqRun]
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | hi
    · rw [h]
      exact zero_mulVec _
    · rw [ih hi, mulVec_zero]

/-- If no probe occurs among the first letters, then both probes are left. -/
theorem mul_rest [Fintype β] (w : ℕ → Bool ⊕ β) (r : ℕ) (ς : ℝ) (g : (ι → ℝ) → ℝ) (h0 : g 0 = 0) :
    g (seqRun (ext0 B) w v₀ r) * rest (mark ς) r w = g (seqRun (ext0 B) w v₀ r) * (1 + ς) := by
  by_cases h : ∃ i < r, ∃ s, w i = .inl s
  · obtain ⟨i, hi, s, hs⟩ := h
    rw [seqRun_probe_zero B w hi hs, h0, zero_mul, zero_mul]
  · have h1 : ∀ i ∈ range r, mark ς (w i) = 0 := by
      intro i hi
      rcases hw : w i with s | b
      · exact absurd ⟨i, mem_range.mp hi, s, hw⟩ h
      · rfl
    rw [rest, sum_congr rfl h1]
    simp [Fintype.sum_sum_type, mark]

section Average

variable [Fintype β] [DecidableEq β] {n : ℕ} [NeZero n]

omit [Fintype ι] [Fintype β] [DecidableEq β] in
theorem ord_shift (e : Fin n ≃ Bool ⊕ β) (p : ℕ) : ord e (n - 1 + (p + 1)) = ord e p := by
  have h : n - 1 + (p + 1) = p + n := by
    have := NeZero.pos n
    omega
  rw [h, ord, ord]
  congr 1
  ext
  simp

omit [Fintype β] [DecidableEq β] in
theorem depOn_run (r : ℕ) (g : (ι → ℝ) → ℝ) :
    DepOn r fun w : ℕ → Bool ⊕ β => g (seqRun (ext0 B) w v₀ r) := fun w w' h => by
  simp only [seqRun_congr (ext0 B) h]

/-- The average of the norm part. -/
theorem avg_norm {k : ℕ} (hkn : k ≤ n) :
    avg n (fun w : ℕ → Bool ⊕ β => (st B v₀ 0 w k).2 ⬝ᵥ (st B v₀ 0 w k).2) =
      ∑ r ∈ range k, 2 / ((n : ℝ) - r) * avg n (fun w : ℕ → Bool ⊕ β =>
        seqRun (ext0 B) w v₀ r ⬝ᵥ seqRun (ext0 B) w v₀ r) := by
  simp only [st_split B v₀ _ 1 k (fun v => v ⬝ᵥ v) (by simp) (by simp)]
  rw [avg_sum, ← sum_range_reflect]
  refine sum_congr rfl fun p hp => ?_
  have hp := mem_range.mp hp
  have hq : k - 1 - (k - 1 - p) = p := by omega
  rw [hq]
  generalize k - 1 - p = q
  have h1 := avg_shift (n := n) (q + 1) fun w : ℕ → Bool ⊕ β =>
    seqRun (ext0 B) w v₀ p ⬝ᵥ seqRun (ext0 B) w v₀ p * mark 1 (w (n - 1))
  have h2 := avg_fresh_eq (n := n) (r := p) (j := n - 1) (by omega) (by omega)
    (depOn_run B v₀ p fun v => v ⬝ᵥ v) (mark 1)
  have h3 := avg_fresh (n := n) (r := p) (by omega) (depOn_run B v₀ p fun v => v ⬝ᵥ v) (mark 1)
  simp only [mul_rest B v₀ _ p 1 (fun v => v ⬝ᵥ v) (by simp)] at h3
  have hnp : (0 : ℝ) < (n : ℝ) - p := by
    rw [sub_pos]
    exact_mod_cast (by omega : p < n)
  rw [← h2, ← h1] at h3
  have h4 : avg n (fun w : ℕ → Bool ⊕ β => seqRun (ext0 B) w v₀ p ⬝ᵥ seqRun (ext0 B) w v₀ p *
      (1 + 1)) = 2 * avg n (fun w : ℕ → Bool ⊕ β =>
        seqRun (ext0 B) w v₀ p ⬝ᵥ seqRun (ext0 B) w v₀ p) := by
    rw [← avg_mul_left]
    exact avg_congr fun e => by ring
  rw [h4] at h3
  rw [div_mul_eq_mul_div, eq_div_iff hnp.ne', ← h3, mul_comm]
  congr 1
  refine avg_congr fun e => ?_
  simp only [ord_shift]
  rw [mul_comm]

/-- The average of a product of two probe signs with `r` letters in between. -/
theorem avg_pair {r p : ℕ} (hr : r + 1 < n) :
    avg n (fun w : ℕ → Bool ⊕ β => mark (-1) (w (r + (p + 1))) * (mark (-1) (w p) *
        (v₀ ⬝ᵥ seqRun (ext0 B) (fun i => w (i + (p + 1))) v₀ r))) =
      -2 / (((n : ℝ) - r) * ((n : ℝ) - r - 1)) *
        avg n (fun w : ℕ → Bool ⊕ β => v₀ ⬝ᵥ seqRun (ext0 B) w v₀ r) := by
  have h1 := avg_shift (n := n) (p + 1) fun w : ℕ → Bool ⊕ β =>
    v₀ ⬝ᵥ seqRun (ext0 B) w v₀ r * mark (-1) (w r) * mark (-1) (w (n - 1))
  have hd := depOn_run B v₀ r fun v => v₀ ⬝ᵥ v
  have hd' : DepOn (r + 1) fun w : ℕ → Bool ⊕ β =>
      v₀ ⬝ᵥ seqRun (ext0 B) w v₀ r * mark (-1) (w r) :=
    (hd.mono r.le_succ).mul fun w w' hw => by rw [hw r r.lt_succ_self]
  have h2 := avg_fresh_eq (n := n) (r := r + 1) (j := n - 1) (by omega) (by omega) hd' (mark (-1))
  have h3 := avg_fresh_two (n := n) hr hd (mark (-1))
  have h4 : ∀ w : ℕ → Bool ⊕ β, v₀ ⬝ᵥ seqRun (ext0 B) w v₀ r * (rest (mark (-1)) r w ^ 2 -
      rest (fun a => mark (-1) a ^ 2) r w) = -2 * (v₀ ⬝ᵥ seqRun (ext0 B) w v₀ r) := by
    intro w
    have h5 := mul_rest B v₀ w r (-1) (fun v => v₀ ⬝ᵥ v) (by simp)
    have h6 := mul_rest B v₀ w r 1 (fun v => v₀ ⬝ᵥ v) (by simp)
    have h7 : (fun a : Bool ⊕ β => mark (-1) a ^ 2) = mark 1 := by
      funext a
      rcases a with (_ | _) | _ <;> simp [mark]
    rw [h7]
    linear_combination rest (mark (-1)) r w * h5 - h6
  simp only [h4] at h3
  rw [avg_mul_left, ← h2, ← h1] at h3
  have hnp : (0 : ℝ) < (n : ℝ) - r - 1 := by
    have : ((r + 1 : ℕ) : ℝ) < n := by exact_mod_cast hr
    push_cast at this
    linarith
  rw [div_mul_eq_mul_div, eq_div_iff (by nlinarith), ← h3, mul_comm]
  congr 1
  refine avg_congr fun e => ?_
  simp only [ord_shift]
  ring

omit [Fintype β] [DecidableEq β] in
theorem st_fst (w : ℕ → Bool ⊕ β) (k : ℕ) : (st B v₀ 0 w k).1 =
    ∑ q ∈ range k, mark (-1) (w q) * (v₀ ⬝ᵥ (st B v₀ 0 w q).2) := by
  induction k with
  | zero => simp [st]
  | succ k ih =>
    rw [sum_range_succ, ← ih, st]
    rcases w k with s | b
    · cases s <;> simp [mark, sgn]
    · simp [mark]

theorem sum_triangle (f : ℕ → ℝ) (k : ℕ) :
    ∑ q ∈ range k, ∑ r ∈ range q, f r = ∑ r ∈ range k, ((k : ℝ) - 1 - r) * f r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    push_cast
    rw [← sum_add_distrib, ← sub_eq_zero, ← sub_sub, ← sum_sub_distrib]
    have : ∑ r ∈ range k, (((k : ℝ) - 1 - r) * f r + f r - ((k : ℝ) + 1 - 1 - r) * f r) = 0 :=
      sum_eq_zero fun r _ => by ring
    rw [this]
    ring

/-- The average of the linear part. -/
theorem avg_linear {k : ℕ} (hkn : k ≤ n) :
    avg n (fun w : ℕ → Bool ⊕ β => (st B v₀ 0 w k).1) =
      ∑ r ∈ range k, ((k : ℝ) - 1 - r) * (-2 / (((n : ℝ) - r) * ((n : ℝ) - r - 1)) *
        avg n (fun w : ℕ → Bool ⊕ β => v₀ ⬝ᵥ seqRun (ext0 B) w v₀ r)) := by
  simp only [st_fst]
  rw [avg_sum, ← sum_triangle]
  refine sum_congr rfl fun q hq => ?_
  have hq := mem_range.mp hq
  simp only [st_split B v₀ _ (-1) q (fun v => v₀ ⬝ᵥ v) (by simp) (by simp), mul_sum]
  rw [avg_sum, ← sum_range_reflect]
  refine sum_congr rfl fun p hp => ?_
  have hp := mem_range.mp hp
  rw [show q - 1 - (q - 1 - p) = p by omega, ← avg_pair B v₀ (p := q - 1 - p) (by omega)]
  refine avg_congr fun e => ?_
  rw [show p + (q - 1 - p + 1) = q by omega]

/-- Averages over distinct letters of all labels and of `β`. -/
theorem avg_ext0 {M : ℕ} [NeZero M] (hM : Fintype.card β = M) (hn : n = M + 2) {r : ℕ} (hr : r ≤ M)
    (g : (ι → ℝ) → ℝ) (h0 : g 0 = 0) :
    (n : ℝ) * (n - 1) * avg n (fun w : ℕ → Bool ⊕ β => g (seqRun (ext0 B) w v₀ r)) =
      ((n : ℝ) - r) * (n - r - 1) * avg M (fun w : ℕ → β => g (seqRun B w v₀ r)) := by
  have hcard : Fintype.card (Bool ⊕ β) = n := by simp [hM, hn, Nat.add_comm]
  have h1 := sum_injective hcard (by omega : r ≤ n) fun t => g (run (ext0 B) r t v₀)
  have h2 := sum_injective hM hr fun t => g (run B r t v₀)
  simp only [run_eq] at h1 h2
  have h3 : ∑ t : Fin r → β with Function.Injective t, g (run B r t v₀) =
      ∑ t : Fin r → Bool ⊕ β with Function.Injective t, g (run (ext0 B) r t v₀) := by
    refine sum_of_injOn (fun t i => Sum.inr (t i)) ?_ ?_ ?_ ?_
    · exact fun t _ t' _ h => funext fun i => Sum.inr_injective (congrFun h i)
    · intro t ht
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ht ⊢
      exact Sum.inr_injective.comp ht
    · intro t ht ht'
      obtain ⟨i, s, hs⟩ : ∃ i s, t i = .inl s := by
        by_contra h
        push Not at h
        have h4 : ∀ i, ∃ b, t i = .inr b := fun i => by
          rcases hi : t i with s | b
          · exact absurd hi (h i s)
          · exact ⟨b, rfl⟩
        choose f hf using h4
        refine ht' ⟨f, ?_, funext fun i => (hf i).symm⟩
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        exact fun i j hij => (mem_filter.mp ht).2 (by rw [hf, hf, hij])
      let w : ℕ → Bool ⊕ β := fun j => if h : j < r then t ⟨j, h⟩ else .inl true
      have hw : (fun i : Fin r => w i) = t := by
        funext j
        simp [w]
      rw [← hw, run_eq, seqRun_probe_zero B w i.2 (s := s) (by simp [w, hs]), h0]
    · intro t _
      have := WeakVarSmallBand.run_equiv (Sum.inr : β → Bool ⊕ β) (ext0 B) r t v₀
      rw [← this]
      rfl
  rw [h1, h2] at h3
  have h5 : ((M + 2).descFactorial r : ℝ) * ((M + 2 - r) * (M + 1 - r)) =
      (M + 2) * (M + 1) * M.descFactorial r := by
    have e : (M + 2).descFactorial (r + 2) = (M + 2) * ((M + 1) * M.descFactorial r) := by
      rw [Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ]
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ,
      show M + 2 - (r + 1) = M + 1 - r by omega] at e
    have e' := congrArg (Nat.cast (R := ℝ)) e
    push_cast [Nat.cast_sub (by omega : r ≤ M + 2), Nat.cast_sub (by omega : r ≤ M + 1)] at e'
    linear_combination e'
  have h6 : (0 : ℝ) < M.descFactorial r := by exact_mod_cast Nat.descFactorial_pos.mpr hr
  subst hn
  push_cast
  have h7 : ((M : ℝ) + 2) * (M + 2 - 1) * M.descFactorial r *
      avg (M + 2) (fun w : ℕ → Bool ⊕ β => g (seqRun (ext0 B) w v₀ r)) =
      M.descFactorial r * (((M : ℝ) + 2 - r) * (M + 2 - r - 1) *
        avg M (fun w : ℕ → β => g (seqRun B w v₀ r))) := by
    linear_combination (-(avg (M + 2) fun w : ℕ → Bool ⊕ β => g (seqRun (ext0 B) w v₀ r))) * h5 -
      ((M : ℝ) + 2 - r) * (M + 1 - r) * h3
  exact mul_left_cancel₀ h6.ne' (by linear_combination h7)

end Average

/-- The second-order criterion. -/
theorem not_holds_of_second_order [Fintype β] [DecidableEq β] {M n k d : ℕ} [NeZero M]
    (hM : Fintype.card β = M) (hn : n = M + 2) (hk : 0 < k) (hkM : k ≤ M)
    (hB : ∀ b, (B b).PosSemidef) (hv : v₀ ⬝ᵥ v₀ = 1) (J : Option ι ↪ Fin d) {μ : ℝ} (hμ : μ < 1)
    (hN : ∀ x, iid B k x ≤ (n : ℝ) ^ k * (μ * (x ⬝ᵥ x)))
    (hF : 2 * ∑ r ∈ range k, ((k : ℝ) - 1 - r) * avg M (fun w : ℕ → β => v₀ ⬝ᵥ seqRun B w v₀ r) <
      ∑ r ∈ range k, (((n : ℝ) - 1 - r) *
        avg M (fun w : ℕ → β => seqRun B w v₀ r ⬝ᵥ seqRun B w v₀ r) -
          ((n : ℝ) - 1) * (iid B r v₀ / (n : ℝ) ^ r))) : ¬ WeakVarHolds n k d := by
  have : NeZero n := ⟨by omega⟩
  have hn2 : (2 : ℝ) < n := by
    have := NeZero.pos M
    exact_mod_cast (by omega : 2 < n)
  refine not_holds_of_limit B v₀ (by omega) hk (by omega) hB hv J hμ hN ?_
  have h1 : avg n (fun w : ℕ → Bool ⊕ β => dn B v₀ 0 w k) =
      2 * avg n (fun w : ℕ → Bool ⊕ β => (st B v₀ 0 w k).1) +
        avg n (fun w : ℕ → Bool ⊕ β => (st B v₀ 0 w k).2 ⬝ᵥ (st B v₀ 0 w k).2) := by
    rw [← avg_mul_left, ← avg_add]
    exact avg_congr fun e => by simp [dn]
  have hpos : (0 : ℝ) < n * (n - 1) := by nlinarith
  have hr : ∀ r ∈ range k, (0 : ℝ) < n - r - 1 := fun r hr => by
    have : ((r + 1 : ℕ) : ℝ) < n := by exact_mod_cast (by have := mem_range.mp hr; omega)
    push_cast at this
    linarith
  have h2 : ∀ r ∈ range k, 2 / ((n : ℝ) - r) * avg n (fun w : ℕ → Bool ⊕ β =>
      seqRun (ext0 B) w v₀ r ⬝ᵥ seqRun (ext0 B) w v₀ r) = 2 / (n * (n - 1)) *
        (((n : ℝ) - 1 - r) * avg M (fun w : ℕ → β => seqRun B w v₀ r ⬝ᵥ seqRun B w v₀ r)) := by
    intro r hr'
    have h3 := avg_ext0 B v₀ hM hn (by have := mem_range.mp hr'; omega : r ≤ M)
      (fun v => v ⬝ᵥ v) (by simp)
    have h4 : (0 : ℝ) < n - r := by linarith [hr r hr']
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff h4.ne' hpos.ne']
    linear_combination 2 * h3
  have h3 : ∀ r ∈ range k, ((k : ℝ) - 1 - r) * (-2 / (((n : ℝ) - r) * ((n : ℝ) - r - 1)) *
      avg n (fun w : ℕ → Bool ⊕ β => v₀ ⬝ᵥ seqRun (ext0 B) w v₀ r)) = -(2 / (n * (n - 1))) *
        (((k : ℝ) - 1 - r) * avg M (fun w : ℕ → β => v₀ ⬝ᵥ seqRun B w v₀ r)) := by
    intro r hr'
    have h3 := avg_ext0 B v₀ hM hn (by have := mem_range.mp hr'; omega : r ≤ M)
      (fun v => v₀ ⬝ᵥ v) (by simp)
    have h4 := hr r hr'
    have h5 : (0 : ℝ) < n - r := by linarith
    have h6 : (-2 / (((n : ℝ) - r) * ((n : ℝ) - r - 1)) *
      avg n (fun w : ℕ → Bool ⊕ β => v₀ ⬝ᵥ seqRun (ext0 B) w v₀ r)) = -(2 / (n * (n - 1))) *
        avg M (fun w : ℕ → β => v₀ ⬝ᵥ seqRun B w v₀ r) := by
      rw [← neg_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_eq_div_iff (by positivity) hpos.ne']
      linear_combination -2 * h3
    rw [h6]
    ring
  have h4 : ∀ r ∈ range k, iid B r v₀ / (n : ℝ) ^ (r + 1) =
      1 / (n * (n - 1)) * (((n : ℝ) - 1) * (iid B r v₀ / (n : ℝ) ^ r)) := by
    intro r _
    have h5 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h6 : (n : ℝ) ≠ 0 := by linarith
    rw [pow_succ]
    field_simp
  rw [h1, avg_linear B v₀ (by omega), avg_norm B v₀ (by omega), sum_congr rfl h2, sum_congr rfl h3,
    sum_congr rfl h4]
  rw [sum_sub_distrib] at hF
  simp only [← mul_sum] at hF ⊢
  have h5 := mul_lt_mul_of_pos_left hF (by positivity : (0 : ℝ) < 2 / (n * (n - 1)))
  have h6 : (1 : ℝ) / (n * (n - 1)) = 2 / (n * (n - 1)) / 2 := by ring
  rw [h6]
  linarith

end AutoMath.WeakVarAllK
