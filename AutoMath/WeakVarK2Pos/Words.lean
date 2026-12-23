module

public import AutoMath.RechtReL7Core.Gram
public import AutoMath.RechtReL7Core.Identity
public import AutoMath.WeakVarK2Pos.Defs

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The word identity for products of length two

The coefficients `coefZ` of a certificate depend only on the pattern of the word, and the sum of all
words with these coefficients is a sum of four positive semidefinite matrices.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

/-! ### Renaming of letters -/

section Map

variable {β γ : Type*} [DecidableEq β] [DecidableEq γ]

theorem mem_letters {x : γ} : ∀ {u : List γ}, x ∈ letters u ↔ x ∈ u
  | [] => by simp [letters]
  | y :: u => by
    rw [letters]
    split_ifs with h
    · rw [mem_letters, List.mem_cons]
      exact ⟨Or.inr, fun h1 => h1.elim (fun h2 => h2 ▸ h) id⟩
    · rw [List.mem_cons, List.mem_cons, mem_letters]

theorem nodup_letters : ∀ u : List γ, (letters u).Nodup
  | [] => List.nodup_nil
  | y :: u => by
    rw [letters]
    split_ifs with h
    · exact nodup_letters u
    · exact List.nodup_cons.mpr ⟨fun h1 => h (mem_letters.mp h1), nodup_letters u⟩

variable {f : β → γ} {A : Set β}

theorem letters_map (hf : A.InjOn f) : ∀ u : List β, (∀ x ∈ u, x ∈ A) →
    letters (u.map f) = (letters u).map f
  | [], _ => rfl
  | y :: u, h => by
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, letters, letters, letters_map hf u h.2]
    simp only [mem_map_of_injOn hf h.1 h.2]
    split_ifs <;> rfl

omit [DecidableEq β] [DecidableEq γ] in
theorem sumZ_map (f : β → γ) (g : γ → ZPoly) (g' : β → ZPoly) : ∀ l : List β,
    (∀ x ∈ l, g (f x) = g' x) → sumZ g (l.map f) = sumZ g' l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, sumZ, sumZ, h.1, sumZ_map f g g' l h.2]

omit [DecidableEq β] [DecidableEq γ] in
theorem gate_map (f : β → γ) (L : ℕ) (u v : List β) (p : ZPoly) :
    gate L (u.map f) (v.map f) p = gate L u v p := by
  simp only [gate, List.length_map]

variable (hf : A.InjOn f) (C : Cert) {u v : List β} (hu : ∀ x ∈ u, x ∈ A) (hv : ∀ x ∈ v, x ∈ A)
include hf hu hv

theorem star_map (a : ℤ) (b : List β) (hb : ∀ x ∈ b, x ∈ A) (Fs : List Fam) :
    starRHS a (b.map f) (u.map f) (v.map f) Fs = starRHS a b u v Fs :=
  starRHS_map hf a b u v hb hu hv Fs

theorem star_map_nil (a : ℤ) (Fs : List Fam) :
    starRHS a [] (u.map f) (v.map f) Fs = starRHS a [] u v Fs :=
  star_map hf hu hv a [] (by simp) Fs

theorem kerS_map : kerS C (u.map f) (v.map f) = kerS C u v := by
  have hl : ∀ x ∈ letters u, x ∈ A := fun x hx => hu x (mem_letters.mp hx)
  rw [kerS, kerS, star_map_nil hf hu hv, letters_map hf u hu]
  congr 2
  · exact sumZ_map f _ _ _ fun x hx => star_map hf hu hv _ [x] (by simpa using hl x hx) _
  · refine sumZ_map f _ _ _ fun x hx => sumZ_map f _ _ _ fun y hy => ?_
    simp only [hf.eq_iff (hl x hx) (hl y hy)]
    rw [← star_map hf hu hv _ [x, y] (by simpa using ⟨hl x hx, hl y hy⟩), List.map_cons,
      List.map_cons, List.map_nil]

theorem cutA_map : cutA C (u.map f) (v.map f) = cutA C u v := by
  cases v with
  | nil => rfl
  | cons x v =>
    rw [List.forall_mem_cons] at hv
    rw [List.map_cons, cutA, cutA, gate_map, ← star_map hf hu hv.2 _ [x] (by simpa using hv.1),
      List.map_cons, List.map_nil]

theorem cutT_map : cutT C (u.map f) (v.map f) = cutT C u v := by
  match v, hv with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl
  | x :: y :: z :: t :: v, hv =>
    simp only [List.forall_mem_cons] at hv
    obtain ⟨hx, hy, hz, ht, hv⟩ := hv
    simp only [List.map_cons, cutT, gate_map, star_map_nil hf hu hv, hf.eq_iff hx ht,
      hf.eq_iff hy hz]

theorem cutP_map : cutP C (u.map f) (v.map f) = cutP C u v := by
  match v, hv with
  | [], _ | [_], _ => rfl
  | x :: y :: v, hv =>
    simp only [List.forall_mem_cons] at hv
    obtain ⟨hx, hy, hv⟩ := hv
    simp only [List.map_cons, cutP, gate_map, star_map_nil hf hu hv, hf.eq_iff hx hy]

theorem cutZ_map : cutZ C (u.map f) (v.map f) = cutZ C u v := by
  simp only [cutZ, gate_map, kerS_map hf C hu hv, cutA_map hf C hu hv, cutT_map hf C hu hv,
    cutP_map hf C hu hv, star_map_nil hf hu hv]

omit hu hv in
theorem coefZ_map (w : List β) (hw : ∀ x ∈ w, x ∈ A) : coefZ C (w.map f) = coefZ C w := by
  rw [coefZ, coefZ, List.length_map]
  congr 1
  funext i
  rw [← List.map_take, ← List.map_reverse, ← List.map_drop]
  exact cutZ_map hf C (fun x hx => hw x (List.mem_of_mem_take (List.mem_reverse.mp hx)))
    fun x hx => hw x (List.mem_of_mem_drop hx)

end Map

/-! ### Real values -/

section Values

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

theorem evalR_sumZ (s : ℝ) {α : Type*} (f : α → ZPoly) :
    ∀ l : List α, ZPoly.evalR (sumZ f l) s = (l.map fun x => ZPoly.evalR (f x) s).sum
  | [] => rfl
  | x :: l => by rw [sumZ, ZPoly.evalR_add, evalR_sumZ s f l, List.map_cons, List.sum_cons]

theorem evalR_sumZ_letters (s : ℝ) (f : γ → ZPoly) (u : List γ)
    (h : ∀ x, x ∉ u → ZPoly.evalR (f x) s = 0) :
    ZPoly.evalR (sumZ f (letters u)) s = ∑ x, ZPoly.evalR (f x) s := by
  rw [evalR_sumZ, ← List.sum_toFinset _ (nodup_letters u)]
  refine sum_subset (subset_univ _) fun x _ hx => h x fun h1 => hx ?_
  rw [List.mem_toFinset, mem_letters]
  exact h1

/-- The value of `F` at the word without the prefix `m`, and zero if the lengths exceed `L`. -/
def pre (L : ℕ) (F : List γ → List γ → ℝ) (m u r : List γ) : ℝ :=
  if u.length ≤ L ∧ m <+: r ∧ (r.drop m.length).length ≤ L then F u (r.drop m.length) else 0

omit [Fintype γ] in
theorem pre_length {L : ℕ} {F : List γ → List γ → ℝ} {m u r : List γ} {M : ℕ}
    (hM : 2 * L + m.length ≤ M) (h : M < u.length + r.length) : pre L F m u r = 0 := by
  rw [pre, ite_eq_right]
  rintro ⟨h1, h2, h3⟩
  rw [List.length_drop] at h3
  have := h2.length_le
  omega

omit [Fintype γ] [DecidableEq γ] in
theorem evalR_gate (L : ℕ) (u v : List γ) (p : ZPoly) (s : ℝ) : ZPoly.evalR (gate L u v p) s =
    if u.length ≤ L ∧ v.length ≤ L then ZPoly.evalR p s else 0 := by
  by_cases h : u.length ≤ L ∧ v.length ≤ L
  · have : (Nat.ble u.length L && Nat.ble v.length L) = true := by
      rw [Bool.and_eq_true]
      exact ⟨Nat.ble_eq_true_of_le h.1, Nat.ble_eq_true_of_le h.2⟩
    rw [ite_eq_left h, gate, this, Bool.cond_true]
  · have : (Nat.ble u.length L && Nat.ble v.length L) = false := by
      rw [Bool.eq_false_iff, ne_eq, Bool.and_eq_true]
      exact fun h' => h ⟨Nat.le_of_ble_eq_true h'.1, Nat.le_of_ble_eq_true h'.2⟩
    rw [ite_eq_right h, gate, this, Bool.cond_false]
    rfl

omit [Fintype γ] in
theorem evalR_gate_pre (L : ℕ) (u v : List γ) (p : List γ → List γ → ZPoly) (s : ℝ) :
    ZPoly.evalR (gate L u v (p u v)) s = pre L (fun u v => ZPoly.evalR (p u v) s) [] u v := by
  rw [evalR_gate, pre]
  simp only [List.nil_prefix, true_and, List.length_nil, List.drop_zero]

variable (C : Cert) (s : ℝ)

theorem evalR_cutA (u v : List γ) : ZPoly.evalR (cutA C u v) s =
    ∑ x, pre C.LA (fun u v => ZPoly.evalR (starRHS (C.n₀ - 1) [x] u v C.A) s) [x] u v := by
  cases v with
  | nil => simp [cutA, pre]
  | cons y v =>
    rw [cutA, evalR_gate, sum_eq_single y]
    · simp [pre]
    · intro x _ hx
      simp [pre, List.cons_prefix_cons, hx]
    · simp

theorem evalR_cutT (u v : List γ) : ZPoly.evalR (cutT C u v) s =
    ∑ x, ∑ y, pre C.LT (fun u v => ZPoly.evalR (starRHS C.n₀ [] u v C.T) s) [x, y, y, x] u v := by
  match v with
  | [] | [_] | [_, _] | [_, _, _] => simp [cutT, pre, List.cons_prefix_cons]
  | a :: b :: c :: d :: v =>
    have e : ∀ x y, [x, y, y, x] <+: a :: b :: c :: d :: v ↔ x = a ∧ y = b ∧ a = d ∧ b = c := by
      intro x y
      simp only [List.cons_prefix_cons, List.nil_prefix, and_true]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
    rw [cutT, sum_eq_single a, sum_eq_single b]
    · simp only [pre, e, true_and, List.length_cons, List.length_nil, List.drop_succ_cons,
        List.drop_zero]
      by_cases h : a = d ∧ b = c
      · rw [ite_eq_left h, evalR_gate]
        simp only [h, true_and, and_self]
      · rw [ite_eq_right h, ite_eq_right fun h1 => h h1.2.1]
        rfl
    · intro y _ hy
      simp [pre, e, hy]
    · simp
    · intro x _ hx
      simp [pre, e, hx]
    · simp

theorem evalR_cutP (u v : List γ) : ZPoly.evalR (cutP C u v) s =
    ∑ x, pre C.LP (fun u v => ZPoly.evalR (starRHS C.n₀ [] u v C.P) s) [x, x] u v := by
  match v with
  | [] | [_] => simp [cutP, pre, List.cons_prefix_cons]
  | a :: b :: v =>
    have e : ∀ x, [x, x] <+: a :: b :: v ↔ x = a ∧ a = b := by
      intro x
      simp only [List.cons_prefix_cons, List.nil_prefix, and_true]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    rw [cutP, sum_eq_single a]
    · simp only [pre, e, true_and, List.length_cons, List.length_nil, List.drop_succ_cons,
        List.drop_zero]
      by_cases h : a = b
      · rw [ite_eq_left h, evalR_gate]
        simp only [h, true_and]
      · rw [ite_eq_right h, ite_eq_right fun h1 => h h1.2.1]
        rfl
    · intro x _ hx
      simp [pre, e, hx]
    · simp

end Values

/-! ### Sums over words -/

section Sums

variable {γ : Type*} [Fintype γ] {d : ℕ}

/-- Sums over pairs of words are sums over words with a cut. -/
theorem sum_cut_of_support (A : γ → Mat d) (M : ℕ) (F : List γ → List γ → ℝ)
    (hF : ∀ u v, M < u.length + v.length → F u v = 0) :
    ∑ w ∈ words γ M, (∑ i ∈ range (w.length + 1), F (w.take i).reverse (w.drop i)) • wordOp A w =
      ∑ u ∈ words γ M, ∑ v ∈ words γ M, F u v • wordOp A (u.reverse ++ v) := by
  simp only [sum_smul]
  rw [← sum_product', sum_sigma']
  symm
  rw [← sum_filter_of_ne (p := fun x : List γ × List γ => x.1.length + x.2.length ≤ M)
    fun x _ hx => not_lt.mp fun h => hx (by rw [hF _ _ h, zero_smul])]
  refine sum_nbij' (fun x : List γ × List γ => (⟨x.1.reverse ++ x.2, x.1.length⟩ :
    (_ : List γ) × ℕ)) (fun x => ((x.1.take x.2).reverse, x.1.drop x.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ h
    simp only [mem_filter, mem_product, mem_words] at h
    simp only [mem_sigma, mem_words, mem_range, List.length_append, List.length_reverse]
    omega
  · rintro ⟨w, i⟩ h
    simp only [mem_sigma, mem_words, mem_range] at h
    simp only [mem_filter, mem_product, mem_words, List.length_reverse, List.length_take,
      List.length_drop]
    omega
  · rintro ⟨u, v⟩ _
    simp
  · rintro ⟨w, i⟩ h
    have hi : i ≤ w.length := Nat.lt_succ_iff.mp (mem_range.mp (mem_sigma.mp h).2)
    simp [hi]
  · rintro ⟨u, v⟩ _
    simp

variable [DecidableEq γ]

theorem sum_pre {A : γ → Mat d} (hA : ∀ i, (A i)ᴴ = A i) {L M : ℕ} (F : List γ → List γ → ℝ)
    (m : List γ) (hM : 2 * L + m.length ≤ M) :
    ∑ u ∈ words γ M, ∑ v ∈ words γ M, pre L F m u v • wordOp A (u.reverse ++ v) =
      ∑ u ∈ words γ L, ∑ v ∈ words γ L, F u v • ((wordOp A u)ᴴ * wordOp A m * wordOp A v) := by
  symm
  refine sum_subset_zero_on_sdiff (fun u hu => ?_) (fun u hu => ?_) fun u hu => ?_
  · rw [mem_words] at hu ⊢
    omega
  · rw [mem_sdiff, mem_words, mem_words] at hu
    refine sum_eq_zero fun v _ => ?_
    rw [pre, ite_eq_right fun h => hu.2 h.1, zero_smul]
  · rw [mem_words] at hu
    refine sum_of_injOn (fun v => m ++ v) ?_ ?_ ?_ ?_
    · exact fun v _ v' _ h => List.append_cancel_left h
    · intro v hv
      simp only [mem_coe, mem_words, List.length_append] at hv ⊢
      omega
    · intro r _ hr
      rw [pre, ite_eq_right, zero_smul]
      rintro ⟨-, h2, h3⟩
      refine hr ⟨r.drop m.length, by simpa using h3, ?_⟩
      obtain ⟨t, rfl⟩ := h2
      simp
    · intro v hv
      rw [mem_words] at hv
      rw [pre, ite_eq_left (by simpa using ⟨hu, hv⟩), conjTranspose_wordOp hA, wordOp_append,
        wordOp_append]
      simp [Matrix.mul_assoc]

end Sums

end AutoMath.WeakVarK2Pos
