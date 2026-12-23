module

public import AutoMath.WeakVarAllK.Probe

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Words with repeated letters

Let `∑ a, ‖B a v‖² ≤ n ‖v‖²`, `‖B a v‖² ≤ γ a ‖v‖²` and `∑ a, γ a ^ 2 ≤ n H`. Then the words of
length `r` with a repeated letter contribute at most `n ^ (r - 1) H r (r - 1) / 2` to
`∑ ‖B … B v‖²`. The second-order criterion follows if a further family of injective words of length
`k - 1` contributes enough.
-/

@[expose] public section

open Matrix Finset

namespace AutoMath.WeakVarAllK

open AutoMath.WeakVarSmallBand (run iid run_succ' sum_run)

variable {β ι : Type*} [Fintype β] [Fintype ι]

omit [Fintype β] in
theorem run_snoc (B : β → Matrix ι ι ℝ) (r : ℕ) (t : Fin r → β) (a : β) (v : ι → ℝ) :
    run B (r + 1) (Fin.snoc t a : Fin (r + 1) → β) v = B a *ᵥ run B r t v := by
  simp [run]

/-- Splitting the last letter. -/
theorem sum_snoc (r : ℕ) (f : (Fin (r + 1) → β) → ℝ) :
    ∑ t, f t = ∑ t : Fin r → β, ∑ a, f (Fin.snoc t a : Fin (r + 1) → β) := by
  rw [← (Fin.snocEquiv fun _ : Fin (r + 1) => β).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

/-- Splitting the first letter. -/
theorem sum_cons (r : ℕ) (f : (Fin (r + 1) → β) → ℝ) :
    ∑ t, f t = ∑ a, ∑ t : Fin r → β, f (Fin.cons a t : Fin (r + 1) → β) := by
  rw [← (Fin.consEquiv fun _ : Fin (r + 1) => β).sum_comp, Fintype.sum_prod_type]
  rfl

open scoped Classical in
/-- The sum of `‖run B t v‖²` over all words of `r` distinct letters. -/
noncomputable def injSum (B : β → Matrix ι ι ℝ) (r : ℕ) (v : ι → ℝ) : ℝ :=
  ∑ t : Fin r → β with Function.Injective t, run B r t v ⬝ᵥ run B r t v

theorem injSum_eq (B : β → Matrix ι ι ℝ) (r : ℕ) (v : ι → ℝ)
    [DecidablePred fun t : Fin r → β => Function.Injective t] : injSum B r v =
      ∑ t : Fin r → β with Function.Injective t, run B r t v ⬝ᵥ run B r t v :=
  sum_congr (by ext; simp) fun _ _ => rfl

theorem iid_sub_injSum (B : β → Matrix ι ι ℝ) (r : ℕ) (v : ι → ℝ)
    [DecidablePred fun t : Fin r → β => Function.Injective t] : iid B r v - injSum B r v =
      ∑ t : Fin r → β, if Function.Injective t then 0 else run B r t v ⬝ᵥ run B r t v := by
  rw [← sum_run, injSum, sum_filter, ← sum_sub_distrib]
  exact sum_congr rfl fun t _ => by split_ifs <;> ring

section Bounds

variable {B : β → Matrix ι ι ℝ} {n H : ℝ} {γ : β → ℝ} (hn : 0 ≤ n)
  (hc : ∀ v, ∑ a, (B a *ᵥ v) ⬝ᵥ (B a *ᵥ v) ≤ n * (v ⬝ᵥ v))
  (hγ : ∀ a v, (B a *ᵥ v) ⬝ᵥ (B a *ᵥ v) ≤ γ a * (v ⬝ᵥ v)) (hγ0 : ∀ a, 0 ≤ γ a) (hH0 : 0 ≤ H)
  (hH : ∑ a, γ a ^ 2 ≤ n * H)

include hn hc

theorem iid_le (r : ℕ) (v : ι → ℝ) : iid B r v ≤ n ^ r * (v ⬝ᵥ v) := by
  induction r generalizing v with
  | zero => simp [iid]
  | succ r ih =>
    calc iid B (r + 1) v ≤ ∑ a, n ^ r * ((B a *ᵥ v) ⬝ᵥ (B a *ᵥ v)) := sum_le_sum fun a _ => ih _
      _ ≤ n ^ r * (n * (v ⬝ᵥ v)) := by
          rw [← mul_sum]
          gcongr
          exact hc v
      _ = _ := by ring

include hγ hγ0 hH0 hH

/-- A letter that is used again at the end. -/
theorem sum_again (r : ℕ) (p : Fin r) (v : ι → ℝ) :
    ∑ t : Fin r → β, (B (t p) *ᵥ run B r t v) ⬝ᵥ (B (t p) *ᵥ run B r t v) ≤
      n ^ r * H * (v ⬝ᵥ v) := by
  induction r generalizing v with
  | zero => exact p.elim0
  | succ r ih =>
    rw [sum_cons]
    simp only [run_succ', Fin.cons_zero, Fin.cons_succ]
    have hv := dot_self_nonneg v
    refine Fin.cases ?_ (fun q => ?_) p
    · simp only [Fin.cons_zero]
      calc ∑ a, ∑ t : Fin r → β, (B a *ᵥ run B r t (B a *ᵥ v)) ⬝ᵥ (B a *ᵥ run B r t (B a *ᵥ v)) ≤
            ∑ a, γ a * (n ^ r * (γ a * (v ⬝ᵥ v))) := by
            refine sum_le_sum fun a _ => ?_
            calc _ ≤ ∑ t : Fin r → β, γ a * (run B r t (B a *ᵥ v) ⬝ᵥ run B r t (B a *ᵥ v)) :=
                  sum_le_sum fun t _ => hγ a _
              _ = γ a * iid B r (B a *ᵥ v) := by rw [← mul_sum, sum_run]
              _ ≤ γ a * (n ^ r * ((B a *ᵥ v) ⬝ᵥ (B a *ᵥ v))) :=
                  mul_le_mul_of_nonneg_left (iid_le hn hc r _) (hγ0 a)
              _ ≤ _ := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hγ a v) (pow_nonneg hn r)) (hγ0 a)
        _ = (∑ a, γ a ^ 2) * (n ^ r * (v ⬝ᵥ v)) := by
            rw [sum_mul]
            exact sum_congr rfl fun a _ => by ring
        _ ≤ n * H * (n ^ r * (v ⬝ᵥ v)) := by gcongr
        _ = _ := by ring
    · simp only [Fin.cons_succ]
      calc _ ≤ ∑ a, n ^ r * H * ((B a *ᵥ v) ⬝ᵥ (B a *ᵥ v)) := sum_le_sum fun a _ => ih q _
        _ ≤ n ^ r * H * (n * (v ⬝ᵥ v)) := by
            rw [← mul_sum]
            gcongr
            exact hc v
        _ = _ := by ring

/-- The words with a repeated letter. -/
theorem sum_repeat (r : ℕ) (v : ι → ℝ) :
    n * (iid B r v - injSum B r v) ≤ r * (r - 1) / 2 * H * n ^ r * (v ⬝ᵥ v) := by
  classical
  rw [iid_sub_injSum]
  induction r with
  | zero =>
    have : ∀ t : Fin 0 → β, Function.Injective t := fun t => Function.injective_of_subsingleton t
    simp [this]
  | succ r ih =>
    have h1 : ∑ t : Fin (r + 1) → β,
        (if Function.Injective t then 0 else run B (r + 1) t v ⬝ᵥ run B (r + 1) t v) ≤
        n * (∑ t : Fin r → β, if Function.Injective t then 0 else run B r t v ⬝ᵥ run B r t v) +
          r * (n ^ r * H * (v ⬝ᵥ v)) := by
      rw [sum_snoc]
      simp only [run_snoc]
      calc _ ≤ ∑ t : Fin r → β, ((if Function.Injective t then 0 else
              ∑ a, (B a *ᵥ run B r t v) ⬝ᵥ (B a *ᵥ run B r t v)) +
            ∑ p, (B (t p) *ᵥ run B r t v) ⬝ᵥ (B (t p) *ᵥ run B r t v)) := by
            refine sum_le_sum fun t _ => ?_
            have hp : 0 ≤ ∑ p, (B (t p) *ᵥ run B r t v) ⬝ᵥ (B (t p) *ᵥ run B r t v) :=
              sum_nonneg fun p _ => dot_self_nonneg _
            by_cases ht : Function.Injective t
            · rw [ite_eq_left ht, zero_add]
              calc _ ≤ ∑ a ∈ univ.image t, (B a *ᵥ run B r t v) ⬝ᵥ (B a *ᵥ run B r t v) := by
                    rw [← sum_subset (subset_univ (univ.image t))]
                    · refine sum_le_sum fun a _ => ?_
                      split_ifs
                      · exact dot_self_nonneg _
                      · exact le_rfl
                    · intro a _ ha
                      rw [ite_eq_left]
                      rw [Fin.snoc_injective_iff]
                      exact ⟨ht, fun ⟨p, hp⟩ => ha (mem_image.mpr ⟨p, mem_univ _, hp⟩)⟩
                _ = _ := sum_image fun p _ q _ h => ht h
            · rw [ite_eq_right ht]
              refine le_add_of_le_of_nonneg (sum_le_sum fun a _ => ?_) hp
              split_ifs
              · exact dot_self_nonneg _
              · exact le_rfl
        _ ≤ _ := by
            rw [sum_add_distrib, sum_comm (s := univ) (t := univ), mul_sum]
            refine add_le_add (sum_le_sum fun t _ => ?_) ?_
            · split_ifs
              · rw [mul_zero]
              · exact hc _
            · calc _ ≤ ∑ _p : Fin r, n ^ r * H * (v ⬝ᵥ v) :=
                    sum_le_sum fun p _ => sum_again hn hc hγ hγ0 hH0 hH r p v
                _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc _ ≤ n * (n * (∑ t : Fin r → β,
            if Function.Injective t then 0 else run B r t v ⬝ᵥ run B r t v) +
              r * (n ^ r * H * (v ⬝ᵥ v))) := mul_le_mul_of_nonneg_left h1 hn
      _ ≤ n * (r * (r - 1) / 2 * H * n ^ r * (v ⬝ᵥ v) + r * (n ^ r * H * (v ⬝ᵥ v))) := by gcongr
      _ = _ := by
          push_cast
          ring

end Bounds

/-! ### Falling factorials -/

/-- The weights in the second-order criterion. -/
theorem descFactorial_gain (M r : ℕ) (hr : r ≤ M) :
    ((M : ℝ) + 1 + r * (r + 1) / 2) * M.descFactorial r ≤ (M + 1 - r) * ((M : ℝ) + 2) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ih := ih (by omega)
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hr
    push_cast at h1
    have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
    rw [Nat.descFactorial_succ]
    push_cast [Nat.cast_sub (by omega : r ≤ M)]
    have h2 : (0 : ℝ) ≤ M.descFactorial r := Nat.cast_nonneg _
    generalize (M.descFactorial r : ℝ) = f at *
    have h3 : ((M : ℝ) + 1 + (r + 1) * (r + 1 + 1) / 2) * f ≤ ((M : ℝ) + 2) ^ (r + 1) := by
      have h4 : (0 : ℝ) < M + 1 - r := by linarith
      refine le_of_mul_le_mul_left ?_ h4
      calc ((M : ℝ) + 1 - r) * ((M + 1 + (r + 1) * (r + 1 + 1) / 2) * f) ≤
            (M + 2) * ((M + 1 + r * (r + 1) / 2) * f) := by
            have h5 : ((M : ℝ) + 1 - r) * (M + 1 + (r + 1) * (r + 1 + 1) / 2) ≤
                (M + 2) * (M + 1 + r * (r + 1) / 2) := by
              nlinarith [mul_nonneg hr0 (mul_nonneg hr0 hr0), mul_nonneg hr0 hr0]
            have := mul_le_mul_of_nonneg_right h5 h2
            linarith
        _ ≤ (M + 2) * ((M + 1 - r) * ((M : ℝ) + 2) ^ r) := by gcongr
        _ = _ := by ring
    have h6 : (0 : ℝ) ≤ M - r := by linarith
    have := mul_le_mul_of_nonneg_left h3 h6
    linarith

/-- The falling factorial is close to the power. -/
theorem le_descFactorial {M K : ℕ} (h : 6 * (K * (K + 2)) ≤ M + 2) (r : ℕ) (hr : r ≤ K) :
    5 * ((M : ℝ) + 2) ^ r ≤ 6 * M.descFactorial r := by
  have hn : (0 : ℝ) < M + 2 := by positivity
  have hK : K * 3 ≤ K * (K + 2) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · exact Nat.mul_le_mul_left _ (by omega)
  have key : ∀ r ≤ K, ((M : ℝ) + 2) ^ r * (M + 2 - r * (K + 2)) ≤
      (M + 2) * M.descFactorial r := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have ih := ih (by omega)
      have hrM : r ≤ M := by omega
      have hr1 : (r : ℝ) ≤ K := by exact_mod_cast (by omega : r ≤ K)
      have h1 : (0 : ℝ) ≤ M - r := by
        rw [sub_nonneg]
        exact_mod_cast hrM
      have h2 : ((M : ℝ) + 2) * (M + 2 - (r + 1) * (K + 2)) ≤
          (M - r) * (M + 2 - r * (K + 2)) := by
        have h3 : (0 : ℝ) ≤ r * (K + 2) := by positivity
        nlinarith [mul_nonneg h3 (r.cast_nonneg : (0 : ℝ) ≤ r)]
      rw [Nat.descFactorial_succ]
      push_cast [Nat.cast_sub hrM]
      calc ((M : ℝ) + 2) ^ (r + 1) * (M + 2 - (r + 1) * (K + 2)) =
            ((M : ℝ) + 2) ^ r * ((M + 2) * (M + 2 - (r + 1) * (K + 2))) := by ring
        _ ≤ ((M : ℝ) + 2) ^ r * ((M - r) * (M + 2 - r * (K + 2))) := by gcongr
        _ = (M - r) * (((M : ℝ) + 2) ^ r * (M + 2 - r * (K + 2))) := by ring
        _ ≤ (M - r) * ((M + 2) * M.descFactorial r) := by gcongr
        _ = _ := by ring
  have h1 := key r hr
  have h2 : 6 * ((r : ℝ) * (K + 2)) ≤ M + 2 := by
    have : r * (K + 2) ≤ K * (K + 2) := Nat.mul_le_mul_right _ hr
    exact_mod_cast (Nat.mul_le_mul_left 6 this).trans h
  have h3 : 0 < ((M : ℝ) + 2) ^ r := by positivity
  refine le_of_mul_le_mul_left ?_ hn
  nlinarith

end AutoMath.WeakVarAllK
