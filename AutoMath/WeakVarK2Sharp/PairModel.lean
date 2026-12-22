module

public import AutoMath.WeakVarK2Sharp.Criterion
public import AutoMath.WeakVarK2Sharp.PairBound

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# A model on ordered pairs

Let `V = ℝ ⊕ ℝ ^ {(i, j) : i ≠ j}`, of dimension `1 + n (n - 1)`. A vector of `V` is a number `f`
and an `n × n` table `X` with zero diagonal. The matrices are

`B a = g_a g_aᵀ + ∑ c, w_ac w_acᵀ`,

where `g_a` and `w_ac` (`w_aa = 0`) depend on eleven numbers and are permuted by the symmetric
group. Quadratic forms on `V` that are invariant under the symmetric group have eight coefficients
(`Form`). The sum `∑ a, k (B a v)` is again such a form, with coefficients `step p k` that are
polynomials in the data. Two steps from the squared norm give the quadratic form of
`∑ a b, B b * B a * B a * B b`.

The result is `not_holds_of_good`: seven inequalities between integers imply that the second
Recht–Ré inequality fails for all `d ≥ 1 + n (n - 1)`.
-/

@[expose] public section

open Matrix Finset

namespace AutoMath.WeakVarK2Sharp

open AutoMath.WeakVarK2 (WeakVarHolds)

variable {n : ℕ}

/-- The index set of the model. -/
abbrev Idx (n : ℕ) : Type := Option {q : Fin n × Fin n // q.1 ≠ q.2}

theorem card_idx (n : ℕ) : Fintype.card (Idx n) = 1 + n * (n - 1) := by
  have h : Fintype.card {q : Fin n × Fin n // q.1 ≠ q.2} = n * n - n := by
    have e : (univ.filter fun q : Fin n × Fin n => q.1 ≠ q.2) =
        (univ : Finset (Fin n)).offDiag := by
      ext q
      simp
    rw [Fintype.card_subtype, e, offDiag_card, card_univ, Fintype.card_fin]
  rw [Fintype.card_option, h, Nat.mul_sub_one, Nat.add_comm]

/-- The vector with first coordinate `f` and table `X`. -/
def vec (f : ℝ) (X : Fin n → Fin n → ℝ) : Idx n → ℝ
  | none => f
  | some q => X q.1.1 q.1.2

/-- The table of a vector. -/
def tab (v : Idx n → ℝ) (i j : Fin n) : ℝ := if h : i ≠ j then v (some ⟨(i, j), h⟩) else 0

theorem tab_diag (v : Idx n → ℝ) (i : Fin n) : tab v i i = 0 := by simp [tab]

theorem vec_tab (v : Idx n → ℝ) : vec (v none) (tab v) = v := by
  funext o
  rcases o with _ | ⟨⟨i, j⟩, h⟩
  · rfl
  · exact dite_eq_left h

theorem tab_vec (f : ℝ) {X : Fin n → Fin n → ℝ} (hX : ∀ i, X i i = 0) : tab (vec f X) = X := by
  funext i j
  by_cases h : i = j
  · subst h
    rw [tab_diag, hX]
  · exact dite_eq_left h

theorem vec_dot (f : ℝ) (X : Fin n → Fin n → ℝ) (v : Idx n → ℝ) :
    vec f X ⬝ᵥ v = f * v none + ∑ i, ∑ j, X i j * tab v i j := by
  rw [dotProduct, Fintype.sum_option, ← Fintype.sum_prod_type']
  congr 1
  rw [← sum_filter_add_sum_filter_not univ (fun q : Fin n × Fin n => q.1 ≠ q.2)]
  rw [sum_eq_zero (s := univ.filter fun q : Fin n × Fin n => ¬ q.1 ≠ q.2), add_zero]
  · rw [sum_subtype (univ.filter fun q : Fin n × Fin n => q.1 ≠ q.2)
      (p := fun q => q.1 ≠ q.2) (by simp)]
    refine sum_congr rfl fun q _ => ?_
    simp only [vec, tab, dite_eq_left q.2]
  · intro q hq
    simp only [mem_filter, mem_univ, true_and, not_not] at hq
    simp [tab, hq]

variable (p : Par ℝ)

/-- The matrices of the model. -/
def B (a : Fin n) : Matrix (Idx n) (Idx n) ℝ :=
  vecMulVec (vec p.D (gT p a)) (vec p.D (gT p a)) +
    ∑ c, vecMulVec (vec 0 (wT p a c)) (vec 0 (wT p a c))

theorem B_posSemidef (a : Fin n) : (B p a).PosSemidef := by
  have h : ∀ u : Idx n → ℝ, (vecMulVec u u).PosSemidef := fun u => by
    simpa using posSemidef_vecMulVec_self_star u
  exact (h _).add (posSemidef_sum _ fun c _ => h _)

theorem B_mulVec (a : Fin n) (v : Idx n → ℝ) : B p a *ᵥ v =
    vec (p.D * (p.D * v none + ∑ i, ∑ j, gT p a i j * tab v i j)) (fun i j =>
      (p.D * v none + ∑ i, ∑ j, gT p a i j * tab v i j) * gT p a i j +
        ∑ c, (∑ i, ∑ j, wT p a c i j * tab v i j) * wT p a c i j) := by
  rw [B, add_mulVec, sum_mulVec]
  simp only [vecMulVec_mulVec, vec_dot, zero_mul, zero_add]
  funext o
  rcases o with _ | q
  · simp [vec, mul_comm]
  · simp [vec, mul_comm]

/-- The value of an invariant form on a vector. -/
def ev (k : Form ℝ) (v : Idx n → ℝ) : ℝ := k.eval (v none) (tab v)

theorem ev_one (v : Idx n → ℝ) : ev Form.one v = v none ^ 2 + ∑ i, ∑ j, tab v i j * tab v i j := by
  simp [ev, Form.eval, Form.one]

theorem dot_self (v : Idx n → ℝ) : v ⬝ᵥ v = ev Form.one v := by
  conv_lhs => rw [← vec_tab v]
  rw [vec_dot, vec_tab, ev_one, sq]

theorem sum_ev (hn : p.n = n) (k : Form ℝ) (v : Idx n → ℝ) :
    ∑ a, ev k (B p a *ᵥ v) = ev (step p k) v := by
  rw [ev, ← sum_eval p k hn (tab_diag v)]
  refine sum_congr rfl fun a _ => ?_
  rw [ev, B_mulVec, tab_vec _ fun i => by simp [gT, wT]]
  rfl

theorem sum_sum_dot (hn : p.n = n) (v : Idx n → ℝ) :
    ∑ b, ∑ a, (B p a *ᵥ B p b *ᵥ v) ⬝ᵥ (B p a *ᵥ B p b *ᵥ v) =
      ev (step p (step p Form.one)) v := by
  simp only [dot_self, sum_ev p hn]

theorem B_special (hn : p.n = n) (a : Fin n) (t : ℝ × ℝ × ℝ × ℝ) :
    B p a *ᵥ vec t.1 (special a t.2.1 t.2.2.1 t.2.2.2) =
      vec (move p t).1 (special a (move p t).2.1 (move p t).2.2.1 (move p t).2.2.2) := by
  obtain ⟨h1, h2⟩ := special_move p hn a t.1 t.2.1 t.2.2.1 t.2.2.2
  rw [B_mulVec, tab_vec _ fun i => by simp [special]]
  exact congrArg₂ vec h1 (funext fun i => funext fun j => h2 i j)

theorem dot_special (hn : p.n = n) (a : Fin n) (t : ℝ × ℝ × ℝ × ℝ) :
    vec t.1 (special a t.2.1 t.2.2.1 t.2.2.2) ⬝ᵥ vec t.1 (special a t.2.1 t.2.2.1 t.2.2.2) =
      sqNorm p t := by
  rw [dot_self, ev_one, tab_vec _ fun i => by simp [special], special_sq, sqNorm, hn]
  simp only [vec]
  ring

theorem special_const (a b : Fin n) (r : ℝ) : special a r r r = special b r r r := by
  funext i j
  simp [special]

/-- Seven inequalities imply that the second Recht–Ré inequality fails. -/
theorem not_holds_of_good_real {d : ℕ} (hn : p.n = n) (hn2 : 2 < n) (hd : 1 + n * (n - 1) ≤ d)
    {μ f r : ℝ} (hμ : 0 < μ) (h : Good p μ f r) : ¬ WeakVarHolds n 2 d := by
  obtain ⟨J⟩ : Nonempty (Idx n ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by rw [card_idx, Fintype.card_fin]; exact hd)
  have a : Fin n := ⟨0, by omega⟩
  refine criterion (by omega) (B p) (B_posSemidef p) J hμ (fun v => ?_)
    (vec f (special a r r r)) ?_
  · rw [sum_sum_dot p hn, dot_self, ev_one]
    exact eval_le p _ hn hn2 (tab_diag v) h (v none)
  · have h4 : ∀ j, (B p j *ᵥ B p j *ᵥ vec f (special a r r r)) ⬝ᵥ
        (B p j *ᵥ B p j *ᵥ vec f (special a r r r)) = sqNorm p (move p (move p (f, r, r, r))) := by
      intro j
      rw [special_const a j, B_special p hn j (f, r, r, r), B_special p hn j, dot_special p hn]
    have h5 := h.2.2.2.2.2.2
    simp only [excess, hn] at h5
    rw [sum_sum_dot p hn, dot_special p hn a (f, r, r, r)]
    simp only [h4, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ev, tab_vec _ fun i => by simp [special], show vec f (special a r r r) none = f from rfl,
      eval_special p _ hn]
    have h6 : sqNorm p (f, r, r, r) = f ^ 2 + n * (n - 1) * r ^ 2 := by
      simp only [sqNorm, hn]
      ring
    rw [h6]
    linarith

/-- The inequalities may be checked over `ℤ`. -/
theorem not_holds_of_good {d : ℕ} (q : Par ℤ) (hn : q.n = n) (hn2 : 2 < n)
    (hd : 1 + n * (n - 1) ≤ d) {μ f r : ℤ} (hμ : 0 < μ) (h : Good q μ f r) :
    ¬ WeakVarHolds n 2 d :=
  not_holds_of_good_real q.toReal (by simp [Par.toReal, hn]) hn2 hd (Int.cast_pos.mpr hμ)
    (good_cast q h)

end AutoMath.WeakVarK2Sharp
