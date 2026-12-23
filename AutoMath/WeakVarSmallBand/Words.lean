module

public import AutoMath.WeakVarK2Sharp.Criterion

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Words of length `k` and a criterion in terms of sums of squares

For `t : Fin k → α` the vector `run B t v` is `B (t (k - 1)) ⋯ B (t 1) B (t 0) v`. The quadratic
form of `wordProd A t` at `v` is `‖run A t' v‖²`, where `t'` is `t` read backwards. Hence the second
Recht–Ré inequality for `n` matrices, words of length `k` and dimension `d` fails as soon as
`∑ t, ‖run B t v‖² ≤ n ^ k μ ‖v‖²` for all `v`, and
`n (n - 1) ⋯ (n - k + 1) μ ‖ψ‖² < ∑ ‖run B t ψ‖²` for some `ψ`, the last sum being over injective
`t`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Matrix Finset

namespace AutoMath.WeakVarSmallBand

open AutoMath.WeakVarK2 (WeakVarHolds E_wo E_wr wordProd wordProd_zero wordProd_succ)
open AutoMath.WeakVarK2Sharp (dot_le_norm_mul norm_le_of_quad dot_mulVec_symm emb emb_dot
  emb_transpose_dot emb_mulVec emb_cancel)

variable {α ι : Type*} [Fintype ι]

/-- The vector `B (t (k - 1)) ⋯ B (t 1) B (t 0) v`. -/
def run (B : α → Matrix ι ι ℝ) : (k : ℕ) → (Fin k → α) → (ι → ℝ) → ι → ℝ
  | 0, _, v => v
  | k + 1, t, v => B (t (Fin.last k)) *ᵥ run B k (fun i => t i.castSucc) v

/-- The first letter can be split off as well. -/
theorem run_succ' (B : α → Matrix ι ι ℝ) (k : ℕ) (t : Fin (k + 1) → α) (v : ι → ℝ) :
    run B (k + 1) t v = run B k (fun i => t i.succ) (B (t 0) *ᵥ v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run, ih fun i => t i.castSucc]
    rfl

/-- The sum of `‖run B t v‖²` over all words of length `k`, by recursion on the first letter. -/
def iid [Fintype α] (B : α → Matrix ι ι ℝ) : ℕ → (ι → ℝ) → ℝ
  | 0, v => v ⬝ᵥ v
  | k + 1, v => ∑ a, iid B k (B a *ᵥ v)

theorem sum_run [Fintype α] (B : α → Matrix ι ι ℝ) (k : ℕ) (v : ι → ℝ) :
    ∑ t : Fin k → α, run B k t v ⬝ᵥ run B k t v = iid B k v := by
  induction k generalizing v with
  | zero => simp [run, iid]
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => α).sum_comp, Fintype.sum_prod_type]
    simp only [run_succ', iid, ← ih]
    rfl

variable {n d : ℕ}

theorem wordProd_transpose (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i)ᵀ = A i)
    (k : ℕ) (t : Fin k → Fin n) : (wordProd A t)ᵀ = wordProd A t := by
  induction k with
  | zero => simp [wordProd_zero]
  | succ k ih => rw [wordProd_succ, transpose_mul, transpose_mul, ih, hA, Matrix.mul_assoc]

theorem quad_wordProd (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i)ᵀ = A i)
    (k : ℕ) (t : Fin k → Fin n) (v : Fin d → ℝ) :
    v ⬝ᵥ wordProd A t *ᵥ v =
      run A k (fun i => t i.rev) v ⬝ᵥ run A k (fun i => t i.rev) v := by
  induction k generalizing v with
  | zero => simp [wordProd_zero, run]
  | succ k ih =>
    rw [wordProd_succ, ← mulVec_mulVec, ← mulVec_mulVec, dot_mulVec_symm (hA _), ih, run_succ']
    simp only [Fin.rev_zero, Fin.rev_succ]

/-- The criterion for matrices of size `d`. -/
theorem not_holds_of_run {k : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).PosSemidef) (hkn : k ≤ n) {μ : ℝ} (hμ : 0 < μ)
    (h1 : ∀ v, iid A k v ≤ (n : ℝ) ^ k * (μ * (v ⬝ᵥ v))) (ψ : Fin d → ℝ)
    (h2 : (n.descFactorial k : ℝ) * (μ * (ψ ⬝ᵥ ψ)) <
      ∑ t : Fin k → Fin n with Function.Injective t, run A k t ψ ⬝ᵥ run A k t ψ) :
    ¬ WeakVarHolds n k d := by
  intro H
  have hs : ∀ i, (A i)ᵀ = A i := fun i => by simpa using (hA i).isHermitian.eq
  have hnk : (0 : ℝ) < (n : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact pow_pos (by exact_mod_cast hk.trans_le hkn) k
  have hf : (0 : ℝ) < n.descFactorial k := by exact_mod_cast Nat.descFactorial_pos.mpr hkn
  have e1 : ∀ v, v ⬝ᵥ E_wr n k d A *ᵥ v = ((n : ℝ) ^ k)⁻¹ * iid A k v := by
    intro v
    rw [E_wr, smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum, smul_eq_mul, ← sum_run,
      ← (Equiv.arrowCongr (Fin.revPerm (n := k)) (Equiv.refl (Fin n))).sum_comp]
    simp [quad_wordProd A hs, Function.comp_def]
  have e2 : ψ ⬝ᵥ E_wo n k d A *ᵥ ψ = ((n.descFactorial k : ℝ))⁻¹ *
      ∑ t : Fin k → Fin n with Function.Injective t, run A k t ψ ⬝ᵥ run A k t ψ := by
    rw [E_wo, smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum, smul_eq_mul]
    simp only [quad_wordProd A hs]
    congr 1
    refine sum_nbij' (fun t i => t i.rev) (fun t i => t i.rev) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_filter, mem_univ, true_and]
      exact fun t ht => ht.comp Fin.rev_injective
    · simp only [mem_filter, mem_univ, true_and]
      exact fun t ht => ht.comp Fin.rev_injective
    · simp
    · simp
    · simp
  have h3 : ‖E_wr n k d A‖ ≤ μ := by
    refine norm_le_of_quad hμ ?_ (fun v => ?_) fun v => ?_
    · simp only [E_wr, transpose_smul, transpose_sum, wordProd_transpose A hs]
    · rw [e1, ← sum_run]
      refine mul_nonneg (inv_nonneg.mpr hnk.le) (sum_nonneg fun t _ => ?_)
      simpa using dotProduct_star_self_nonneg (run A k t v)
    · rw [e1, inv_mul_le_iff₀ hnk]
      exact h1 v
  have h4 := dot_le_norm_mul (E_wo n k d A) ψ
  rw [e2, inv_mul_le_iff₀ hf] at h4
  have h5 : 0 ≤ ψ ⬝ᵥ ψ := by simpa using dotProduct_star_self_nonneg ψ
  have h6 := mul_le_mul_of_nonneg_right ((H A hA).trans h3) h5
  exact absurd (h4.trans (mul_le_mul_of_nonneg_left h6 hf.le)) (not_le.mpr h2)

theorem run_emb (J : ι ↪ Fin d) (B : α → Matrix ι ι ℝ) (k : ℕ) (t : Fin k → α) (v : ι → ℝ) :
    run (fun a => emb J * B a * (emb J)ᵀ) k t (emb J *ᵥ v) = emb J *ᵥ run B k t v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, ih, emb_mulVec, emb_cancel, run]

theorem iid_emb [Fintype α] (J : ι ↪ Fin d) (B : α → Matrix ι ι ℝ) (k : ℕ) (v : ι → ℝ) :
    iid (fun a => emb J * B a * (emb J)ᵀ) k (emb J *ᵥ v) = iid B k v := by
  simp only [← sum_run, run_emb, emb_dot]

theorem iid_equiv [Fintype α] {β : Type*} [Fintype β] (e : β ≃ α) (B : α → Matrix ι ι ℝ) (k : ℕ)
    (v : ι → ℝ) : iid (fun b => B (e b)) k v = iid B k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [iid, ih]
    exact e.sum_comp fun a => iid B k (B a *ᵥ v)

theorem run_equiv {β : Type*} (e : β → α) (B : α → Matrix ι ι ℝ) (k : ℕ) (t : Fin k → β)
    (v : ι → ℝ) : run (fun b => B (e b)) k t v = run B k (fun i => e (t i)) v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, ih, run]

/-- The criterion for matrices labelled by a type with `n` elements and indexed by a type with at
most `d` elements. -/
theorem not_holds_of_labels [Fintype α] [DecidableEq α] {k : ℕ} (hk : 0 < k)
    (hcard : Fintype.card α = n) (hkn : k ≤ n) (B : α → Matrix ι ι ℝ) (hB : ∀ a, (B a).PosSemidef)
    (J : ι ↪ Fin d) {μ : ℝ} (hμ : 0 < μ)
    (h1 : ∀ v, iid B k v ≤ (n : ℝ) ^ k * (μ * (v ⬝ᵥ v))) (ψ : ι → ℝ)
    (h2 : (n.descFactorial k : ℝ) * (μ * (ψ ⬝ᵥ ψ)) <
      ∑ t : Fin k → α with Function.Injective t, run B k t ψ ⬝ᵥ run B k t ψ) :
    ¬ WeakVarHolds n k d := by
  obtain ⟨e⟩ : Nonempty (Fin n ≃ α) := ⟨(Fintype.equivFinOfCardEq hcard).symm⟩
  refine not_holds_of_run (fun i => emb J * B (e i) * (emb J)ᵀ) (fun i => ?_) hkn hμ (fun v => ?_)
    (emb J *ᵥ ψ) ?_
  · simpa using (hB (e i)).mul_mul_conjTranspose_same (emb J)
  · obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have h3 : iid (fun i => emb J * B (e i) * (emb J)ᵀ) (k + 1) v =
        iid B (k + 1) ((emb J)ᵀ *ᵥ v) := by
      rw [← iid_equiv e B]
      simp only [iid, emb_mulVec, iid_emb J fun i => B (e i)]
    rw [h3]
    refine (h1 _).trans ?_
    gcongr
    exact emb_transpose_dot J v
  · rw [emb_dot]
    refine lt_of_lt_of_eq h2 ?_
    refine sum_nbij' (fun t i => e.symm (t i)) (fun t i => e (t i)) ?_ ?_ ?_ ?_ ?_
    · simp only [mem_filter, mem_univ, true_and]
      exact fun t ht => e.symm.injective.comp ht
    · simp only [mem_filter, mem_univ, true_and]
      exact fun t ht => e.injective.comp ht
    · simp
    · simp
    · intro t _
      rw [run_emb J fun i => B (e i), emb_dot, run_equiv e B]
      simp

end AutoMath.WeakVarSmallBand
