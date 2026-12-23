module

public import AutoMath.WeakVarAllK.HopWords
public import AutoMath.WeakVarAllK.Lemma1

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# A criterion for chains that end with a jump

The first theorem bounds both sides of the second-order criterion by the contribution of the
injective words of length `K = k - 1`. The second one splits the labels into hops and jumps, where
a jump annihilates `v₀` and all words of fewer than `K - 1` hops applied to `v₀`.
-/

@[expose] public section

open Matrix Finset

namespace AutoMath.WeakVarAllK

open AutoMath.WeakVarK2 (WeakVarHolds)
open AutoMath.WeakVarSmallBand (run iid sum_run)

section Gain

variable {β ι : Type*} [Fintype β] [Fintype ι]

theorem sum_choose_two (K : ℕ) :
    ∑ r ∈ range (K + 1), (r : ℝ) * (r - 1) / 2 = (K + 1) * K * (K - 1) / 6 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem sum_linear (K : ℕ) : ∑ r ∈ range (K + 1), ((K : ℝ) - r) = K * (K + 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ', ← sub_eq_zero]
    push_cast
    simp only [add_sub_add_right_eq_sub, ih]
    ring

theorem not_holds_of_words {M K d : ℕ} [NeZero M] (hM : Fintype.card β = M)
    (hKM : 6 * (K * (K + 2)) ≤ M + 2) (hK : K + 1 ≤ M) (hK0 : 0 < K) (B : β → Matrix ι ι ℝ)
    (v₀ : ι → ℝ) (hB : ∀ b, (B b).PosSemidef) (hv : v₀ ⬝ᵥ v₀ = 1) (J : Option ι ↪ Fin d)
    {μ : ℝ} (hμ : μ < 1) (hN : ∀ x, iid B (K + 1) x ≤ ((M : ℝ) + 2) ^ (K + 1) * (μ * (x ⬝ᵥ x)))
    {H G : ℝ} (h1 : ∀ r ≤ K, ((M : ℝ) + 2) * (iid B r v₀ - injSum B r v₀) ≤
      r * (r - 1) / 2 * H * ((M : ℝ) + 2) ^ r)
    (h2 : ∀ r < K, iid B r v₀ ≤ ((M : ℝ) + 2) ^ r)
    (h3 : ((M : ℝ) + 2) ^ K * G ≤ injSum B K v₀)
    (hG : H * ((K : ℝ) - 1) / 3 + 11 / 5 < G) : ¬ WeakVarHolds (M + 2) (K + 1) d := by
  classical
  have hK0' : (0 : ℝ) < K := by exact_mod_cast hK0
  have hn : (0 : ℝ) < M + 2 := by positivity
  let I : ℕ → ℝ := fun r => injSum B r v₀
  let s : ℕ → ℝ := fun r => avg M fun w : ℕ → β => seqRun B w v₀ r ⬝ᵥ seqRun B w v₀ r
  have hI : ∀ r ≤ K, I r = M.descFactorial r * s r := by
    intro r hr
    have := sum_injective hM (by omega : r ≤ M) fun t => run B r t v₀ ⬝ᵥ run B r t v₀
    simp only [run_eq] at this
    rw [← this, ← injSum_eq]
  have hI0 : ∀ r, 0 ≤ I r := fun r => sum_nonneg fun t _ => dot_self_nonneg _
  have hIle : ∀ r, I r ≤ iid B r v₀ := fun r => by
    rw [← sum_run]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => dot_self_nonneg _
  have hf : ∀ r ≤ K, (0 : ℝ) < M.descFactorial r := fun r hr => by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hloss : 2 * ∑ r ∈ range (K + 1), (((K + 1 : ℕ) : ℝ) - 1 - r) *
      avg M (fun w : ℕ → β => v₀ ⬝ᵥ seqRun B w v₀ r) ≤ 11 / 10 * (K * (K + 1)) := by
    calc _ ≤ 2 * ∑ r ∈ range (K + 1), ((K : ℝ) - r) * (11 / 10) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun r hr => ?_) (by norm_num)
          have hr := Nat.lt_succ_iff.mp (mem_range.mp hr)
          push_cast
          rw [add_sub_cancel_right]
          rcases hr.eq_or_lt with rfl | hr'
          · simp
          · have hr1 : (r : ℝ) ≤ K := by exact_mod_cast hr
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            have h4 : avg M (fun w : ℕ → β => v₀ ⬝ᵥ seqRun B w v₀ r) ≤ 1 / 2 + 1 / 2 * s r := by
              have h5 := avg_const (n := M) hM (1 / 2 : ℝ)
              nth_rewrite 1 [← h5]
              rw [← avg_mul_left, ← avg_add]
              refine avg_mono fun e => ?_
              have h6 := dot_self_nonneg (v₀ - seqRun B (ord e) v₀ r)
              simp only [sub_dotProduct, dotProduct_sub, hv,
                dotProduct_comm (seqRun B (ord e) v₀ r) v₀] at h6
              linarith
            have h7 : 5 * s r ≤ 6 := by
              have h8 := le_descFactorial hKM r hr
              have h9 := (hI r hr).symm.trans_le ((hIle r).trans (h2 r hr'))
              refine le_of_mul_le_mul_left ?_ (hf r hr)
              linarith
            linarith
      _ = _ := by
          rw [← sum_mul, sum_linear]
          ring
  have hgain : ∑ r ∈ range (K + 1), ((((M + 2 : ℕ) : ℝ) - 1 - r) * s r -
      (((M + 2 : ℕ) : ℝ) - 1) * (iid B r v₀ / ((M + 2 : ℕ) : ℝ) ^ r)) ≥
        ∑ r ∈ range (K + 1), ((r : ℝ) * (r + 1) / 2 * (I r / ((M : ℝ) + 2) ^ r) -
          r * (r - 1) / 2 * H) := by
    refine sum_le_sum fun r hr => ?_
    have hr := Nat.lt_succ_iff.mp (mem_range.mp hr)
    push_cast
    have hp : (0 : ℝ) < ((M : ℝ) + 2) ^ r := by positivity
    have h4 := descFactorial_gain M r (by omega)
    have h5 : ((M : ℝ) + 1 + r * (r + 1) / 2) * (I r / ((M : ℝ) + 2) ^ r) ≤
        ((M : ℝ) + 1 - r) * s r := by
      rw [mul_div_assoc', div_le_iff₀ hp, hI r hr]
      have h6 : 0 ≤ s r := by
        have := hI0 r
        rw [hI r hr] at this
        exact nonneg_of_mul_nonneg_right this (hf r hr)
      have := mul_le_mul_of_nonneg_right h4 h6
      linarith
    have h7 : ((M : ℝ) + 1) * ((iid B r v₀ - I r) / ((M : ℝ) + 2) ^ r) ≤ r * (r - 1) / 2 * H := by
      rw [mul_div_assoc', div_le_iff₀ hp]
      have h8 : ((M : ℝ) + 2) * (iid B r v₀ - I r) ≤ r * (r - 1) / 2 * H * ((M : ℝ) + 2) ^ r :=
        h1 r hr
      linarith [hIle r]
    rw [sub_div] at h7
    linarith
  have htop : (K : ℝ) * (K + 1) / 2 * G - (K + 1) * K * (K - 1) / 6 * H ≤
      ∑ r ∈ range (K + 1), ((r : ℝ) * (r + 1) / 2 * (I r / ((M : ℝ) + 2) ^ r) -
        r * (r - 1) / 2 * H) := by
    rw [sum_sub_distrib, ← sum_mul, sum_choose_two]
    refine sub_le_sub_right ?_ _
    calc (K : ℝ) * (K + 1) / 2 * G ≤ K * (K + 1) / 2 * (I K / ((M : ℝ) + 2) ^ K) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact h3
      _ ≤ _ := single_le_sum (f := fun r : ℕ => (r : ℝ) * (r + 1) / 2 * (I r / ((M : ℝ) + 2) ^ r))
          (fun r _ => mul_nonneg (by positivity) (div_nonneg (hI0 r) (by positivity)))
          (self_mem_range_succ K)
  refine not_holds_of_second_order B v₀ hM rfl K.succ_pos hK hB hv J hμ (fun x => ?_) ?_
  · push_cast
    exact hN x
  · refine hloss.trans_lt (lt_of_lt_of_le ?_ (htop.trans hgain))
    have h4 : (0 : ℝ) < K * (K + 1) / 2 := by positivity
    have := mul_lt_mul_of_pos_left hG h4
    linarith

end Gain

section Jump

variable {α γ ι : Type*} [Fintype α] [Fintype γ] [Fintype ι] (A : α → Matrix ι ι ℝ)
  (D : γ → Matrix ι ι ℝ) {v₀ : ι → ℝ} {L : ℕ}

omit [Fintype α] [Fintype γ] in
theorem run_inl (r : ℕ) (t : Fin r → α) (v : ι → ℝ) :
    run (Sum.elim A D) r (fun i => .inl (t i)) v = run A r t v := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [run, run, ih fun i => t i.castSucc]
    rfl

variable (hD : ∀ r < L, ∀ t : Fin r → α, ∀ c, D c *ᵥ run A r t v₀ = 0)

include hD

omit [Fintype α] [Fintype γ] in
theorem run_jump {r : ℕ} (hr : r ≤ L) (t : Fin r → α ⊕ γ) (h : ∀ t' : Fin r → α,
    t ≠ fun i => .inl (t' i)) : run (Sum.elim A D) r t v₀ = 0 := by
  induction r with
  | zero => exact absurd (Subsingleton.elim _ _) (h Fin.elim0)
  | succ r ih =>
    rw [run]
    by_cases h1 : ∃ t' : Fin r → α, (fun i => t (Fin.castSucc i)) = fun i => .inl (t' i)
    · obtain ⟨t', h1⟩ := h1
      rw [h1, run_inl]
      rcases h2 : t (Fin.last r) with a | c
      · refine absurd ?_ (h (Fin.snoc t' a : Fin (r + 1) → α))
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [h2]
        · simpa using congrFun h1 i
      · exact hD r hr t' c
    · rw [ih (by omega) _ fun t' h2 => h1 ⟨t', h2⟩, mulVec_zero]

/-- Only words of hops contribute. -/
theorem sum_jump {r : ℕ} (hr : r ≤ L) (g : (Fin r → α ⊕ γ) → ℝ)
    (hg : ∀ t, run (Sum.elim A D) r t v₀ = 0 → g t = 0) :
    ∑ t, g t = ∑ t : Fin r → α, g fun i => .inl (t i) := by
  refine (Fintype.sum_of_injective (fun (t : Fin r → α) i => (.inl (t i) : α ⊕ γ)) ?_ _ _ ?_
    fun _ => rfl).symm
  · exact fun t t' h => funext fun i => Sum.inl_injective (congrFun h i)
  · exact fun t ht => hg t (run_jump A D hD hr t fun t' h => ht ⟨t', h.symm⟩)

theorem iid_jump {r : ℕ} (hr : r ≤ L) : iid (Sum.elim A D) r v₀ = iid A r v₀ := by
  rw [← sum_run, sum_jump A D hD hr _ fun t ht => by rw [ht, zero_dotProduct], ← sum_run]
  simp only [run_inl]

variable (hD' : ∀ t : Fin L → α, ¬ Function.Injective t → ∀ c, D c *ᵥ run A L t v₀ = 0)

include hD'

theorem repeat_jump {r : ℕ} (hr : r ≤ L + 1) : iid (Sum.elim A D) r v₀ -
    injSum (Sum.elim A D) r v₀ = iid A r v₀ - injSum A r v₀ := by
  classical
  have hinj : ∀ (r : ℕ) (t : Fin r → α),
      Function.Injective (fun i => (.inl (t i) : α ⊕ γ)) ↔ Function.Injective t := fun r t =>
    ⟨fun h i j hij => h (congrArg Sum.inl hij), fun h => Sum.inl_injective.comp h⟩
  rw [iid_sub_injSum, iid_sub_injSum]
  rcases hr.lt_or_eq with hr | rfl
  · rw [sum_jump A D hD (by omega) _ fun t ht => by simp [ht]]
    simp only [run_inl, hinj]
  · rw [sum_snoc, sum_snoc]
    simp only [run_snoc]
    rw [sum_jump A D hD le_rfl _ fun t ht => by simp [ht]]
    simp only [run_inl, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    refine sum_congr rfl fun t _ => ?_
    have h1 : ∑ c : γ, (if Function.Injective
        (Fin.snoc (fun i => .inl (t i)) (.inr c) : Fin (L + 1) → α ⊕ γ) then 0 else
          (D c *ᵥ run A L t v₀) ⬝ᵥ (D c *ᵥ run A L t v₀)) = 0 := by
      refine sum_eq_zero fun c _ => ?_
      split_ifs with h
      · rfl
      · rw [hD' t, zero_dotProduct]
        intro ht
        refine h (Fin.snoc_injective_iff.mpr ⟨(hinj L t).mpr ht, ?_⟩)
        rintro ⟨i, hi⟩
        exact absurd hi (by simp)
    rw [h1, add_zero]
    refine sum_congr rfl fun a _ => ?_
    have h2 : (Fin.snoc (fun i => .inl (t i)) (.inl a) : Fin (L + 1) → α ⊕ γ) =
        fun i => .inl ((Fin.snoc t a : Fin (L + 1) → α) i) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    simp only [h2, hinj]

omit hD in
/-- The words of `L` hops and one jump. -/
theorem le_injective_jump : ∑ t : Fin L → α, ∑ c, (D c *ᵥ run A L t v₀) ⬝ᵥ (D c *ᵥ run A L t v₀) ≤
    injSum (Sum.elim A D) (L + 1) v₀ := by
  classical
  rw [injSum_eq, ← sum_product']
  let f : (Fin L → α) × γ → Fin (L + 1) → α ⊕ γ := fun p =>
    Fin.snoc (fun i => .inl (p.1 i)) (.inr p.2)
  have hf : Function.Injective f := by
    rintro ⟨t, c⟩ ⟨t', c'⟩ h
    refine Prod.ext (funext fun i => ?_) ?_
    · simpa [f] using congrFun h i.castSucc
    · simpa [f] using congrFun h (Fin.last L)
  have hrun : ∀ p, run (Sum.elim A D) (L + 1) (f p) v₀ = D p.2 *ᵥ run A L p.1 v₀ := fun p => by
    rw [run_snoc, run_inl]
    rfl
  calc _ = ∑ p : (Fin L → α) × γ with Function.Injective p.1,
        (D p.2 *ᵥ run A L p.1 v₀) ⬝ᵥ (D p.2 *ᵥ run A L p.1 v₀) := by
        rw [sum_filter]
        refine sum_congr rfl fun p _ => ?_
        split_ifs with h
        · rfl
        · rw [hD' p.1 h, zero_dotProduct]
    _ = ∑ t ∈ ({p : (Fin L → α) × γ | Function.Injective p.1} : Finset _).map ⟨f, hf⟩,
        run (Sum.elim A D) (L + 1) t v₀ ⬝ᵥ run (Sum.elim A D) (L + 1) t v₀ := by
        rw [sum_map]
        exact sum_congr rfl fun p _ => by rw [Function.Embedding.coeFn_mk, hrun]
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => dot_self_nonneg _
        obtain ⟨p, hp, rfl⟩ := mem_map.mp ht
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        refine (Fin.snoc_injective_iff (x := fun i => (.inl (p.1 i) : α ⊕ γ))
          (x₀ := .inr p.2)).mpr ⟨?_, ?_⟩
        · exact Sum.inl_injective.comp (mem_filter.mp hp).2
        · rintro ⟨i, hi⟩
          exact absurd hi (by simp)

end Jump

end AutoMath.WeakVarAllK
