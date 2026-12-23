module

public import AutoMath.WeakVarK2Pos.Frames
public import AutoMath.WeakVarK2Pos.Words

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# From a certificate to an operator inequality

`Valid.posSemidef`: if `∑ x y, A x * A y * A y * A x ≤ n ^ 2` and `q ∑ x, A x * A x ≤ c`, then
`Q ∑ x ≠ y, A x * A y * A y * A x ≤ Q n (n - 1)`.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

/-- What is required of a certificate at the number `n` of letters, with `s = n - n₀`. -/
structure Valid (C : Cert) (n : ℕ) (s : ℝ) (M : ℕ) : Prop where
  point : s + C.n₀ = n
  goodS₀ : ∀ F ∈ C.S₀, Good F 0 n s
  goodS₁ : ∀ F ∈ C.S₁, Good F 1 n s
  goodS₂ : ∀ F ∈ C.S₂, Good F 2 n s
  goodA : ∀ F ∈ C.A, Good F 1 n s
  goodT : ∀ F ∈ C.T, Good F 0 n s
  goodP : ∀ F ∈ C.P, Good F 0 n s
  marks₁ : marksIn 0 C.S₁ = true
  marks₂ : marksIn 0 C.S₂ = true
  marks₂' : marksIn 1 C.S₂ = true
  lenS : 2 * C.LS ≤ M
  lenA : 2 * C.LA + 1 ≤ M
  lenT : 2 * C.LT + 4 ≤ M
  lenP : 2 * C.LP + 2 ≤ M
  coef : ∀ l ≤ M, ∀ w ∈ allRGS l, ZPoly.evalR (coefZ C w) s = ZPoly.evalR (targetZ C w) s

variable {n d : ℕ}

/-- The form `∑ u v, F u v • u* X v` on words of length at most `L`. -/
noncomputable def form (A : Fin n → Mat d) (L : ℕ) (F : List (Fin n) → List (Fin n) → ℝ)
    (X : Mat d) : Mat d :=
  ∑ u ∈ words (Fin n) L, ∑ v ∈ words (Fin n) L, F u v • ((wordOp A u)ᴴ * X * wordOp A v)

section Form

variable (A : Fin n → Mat d) (L : ℕ) (F : List (Fin n) → List (Fin n) → ℝ)

theorem form_sub (X Y : Mat d) : form A L F (X - Y) = form A L F X - form A L F Y := by
  simp only [form, mul_sub, sub_mul, smul_sub, sum_sub_distrib]

theorem form_smul (r : ℝ) (X : Mat d) : form A L F (r • X) = r • form A L F X := by
  simp only [form, mul_smul_comm, smul_mul_assoc, smul_sum]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => smul_comm _ _ _

theorem form_sum {ι : Type*} (I : Finset ι) (X : ι → Mat d) :
    form A L F (∑ i ∈ I, X i) = ∑ i ∈ I, form A L F (X i) := by
  simp only [form, mul_sum, sum_mul, smul_sum]
  rw [sum_congr rfl fun u _ => sum_comm, sum_comm]

theorem form_star_posSemidef {a : ℤ} {b : List (Fin n)} {s : ℝ} (hb : b.Nodup)
    (hs : s + a + b.length = n) {Fs : List Fam} (hF : ∀ G ∈ Fs, Good G b.length n s) {X : Mat d}
    (hX : X.PosSemidef) :
    (form A L (fun u v => ZPoly.evalR (starRHS a b u v Fs) s) X).PosSemidef :=
  star_psd hb (by rwa [Fintype.card_fin]) _ hX (wordOp A) Fs (by rwa [Fintype.card_fin])

end Form

variable {C : Cert} {s : ℝ} {M : ℕ}

/-- The kernel `S` is a sum over all choices of the marked letters. -/
theorem evalR_kerS (h : Valid C n s M) (u v : List (Fin n)) : ZPoly.evalR (kerS C u v) s =
    ZPoly.evalR (starRHS C.n₀ [] u v C.S₀) s +
      (∑ x, ZPoly.evalR (starRHS (C.n₀ - 1) [x] u v C.S₁) s +
        ∑ x, ∑ y, if x = y then 0 else ZPoly.evalR (starRHS (C.n₀ - 2) [x, y] u v C.S₂) s) := by
  have hif : ∀ x y, ZPoly.evalR (if x = y then [] else starRHS (C.n₀ - 2) [x, y] u v C.S₂) s =
      if x = y then 0 else ZPoly.evalR (starRHS (C.n₀ - 2) [x, y] u v C.S₂) s := by
    intro x y
    split_ifs <;> rfl
  have h2 : ∀ x y, x ∉ u ∨ y ∉ u →
      ZPoly.evalR (if x = y then [] else starRHS (C.n₀ - 2) [x, y] u v C.S₂) s = 0 := by
    intro x y hxy
    rw [hif]
    split_ifs with he
    · rfl
    rcases hxy with hx | hy
    · refine starRHS_zero (x := x) (by simp) hx v s _ ?_
      rw [List.idxOf_cons_self]
      exact h.marks₂
    · refine starRHS_zero (x := y) (by simp) hy v s _ ?_
      rw [List.idxOf_cons_ne _ he, List.idxOf_cons_self]
      exact h.marks₂'
  rw [kerS, ZPoly.evalR_add, ZPoly.evalR_add, evalR_sumZ_letters, evalR_sumZ_letters]
  · congr 2
    refine sum_congr rfl fun x _ => ?_
    rw [evalR_sumZ_letters s _ u fun y hy => h2 x y (Or.inr hy)]
    exact sum_congr rfl fun y _ => hif x y
  · intro x hx
    rw [evalR_sumZ_letters s _ u fun y hy => h2 x y (Or.inr hy)]
    exact sum_eq_zero fun y _ => h2 x y (Or.inl hx)
  · intro x hx
    refine starRHS_zero (x := x) (by simp) hx v s _ ?_
    rw [List.idxOf_cons_self]
    exact h.marks₁

theorem form_kerS_posSemidef (h : Valid C n s M) (A : Fin n → Mat d) :
    (form A C.LS (fun u v => ZPoly.evalR (kerS C u v) s) 1).PosSemidef := by
  have hp := h.point
  have e : form A C.LS (fun u v => ZPoly.evalR (kerS C u v) s) 1 =
      form A C.LS (fun u v => ZPoly.evalR (starRHS C.n₀ [] u v C.S₀) s) 1 +
        (∑ x, form A C.LS (fun u v => ZPoly.evalR (starRHS (C.n₀ - 1) [x] u v C.S₁) s) 1 +
          ∑ x, ∑ y, if x = y then 0 else
            form A C.LS (fun u v => ZPoly.evalR (starRHS (C.n₀ - 2) [x, y] u v C.S₂) s) 1) := by
    have e1 : ∀ x y, (if x = y then 0 else
        form A C.LS (fun u v => ZPoly.evalR (starRHS (C.n₀ - 2) [x, y] u v C.S₂) s) 1) =
        form A C.LS (fun u v => if x = y then 0 else
          ZPoly.evalR (starRHS (C.n₀ - 2) [x, y] u v C.S₂) s) 1 := by
      intro x y
      split_ifs
      · simp [form]
      · rfl
    simp only [e1]
    simp only [form, evalR_kerS h, add_smul, sum_add_distrib, sum_smul]
    congr 2
    · exact (sum_comm.trans (sum_congr rfl fun u _ => sum_comm)).symm
    · symm
      rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  rw [e]
  refine (form_star_posSemidef A _ List.nodup_nil (by simpa using hp) h.goodS₀
    Matrix.PosSemidef.one).add ((Matrix.posSemidef_sum _ fun x _ => ?_).add
      (Matrix.posSemidef_sum _ fun x _ => Matrix.posSemidef_sum _ fun y _ => ?_))
  · refine form_star_posSemidef A _ (List.nodup_singleton x) ?_ h.goodS₁ Matrix.PosSemidef.one
    rw [List.length_singleton, ← hp]
    push_cast
    ring
  · split_ifs with hxy
    · exact Matrix.PosSemidef.zero
    · refine form_star_posSemidef A _ (b := [x, y]) (by simpa using hxy) ?_ h.goodS₂
        Matrix.PosSemidef.one
      rw [List.length_cons, List.length_singleton, ← hp]
      push_cast
      ring

/-- The value of the contribution of a cut. -/
theorem evalR_cutZ (u v : List (Fin n)) : ZPoly.evalR (cutZ C u v) s =
    pre C.LS (fun u v => ZPoly.evalR (kerS C u v) s) [] u v +
      (∑ x, pre C.LA (fun u v => ZPoly.evalR (starRHS (C.n₀ - 1) [x] u v C.A) s) [x] u v +
        ((ZPoly.evalR C.sq s *
              pre C.LT (fun u v => ZPoly.evalR (starRHS C.n₀ [] u v C.T) s) [] u v -
            ∑ x, ∑ y,
              pre C.LT (fun u v => ZPoly.evalR (starRHS C.n₀ [] u v C.T) s) [x, y, y, x] u v) +
          (ZPoly.evalR C.cut s *
              pre C.LP (fun u v => ZPoly.evalR (starRHS C.n₀ [] u v C.P) s) [] u v -
            C.q * ∑ x,
              pre C.LP (fun u v => ZPoly.evalR (starRHS C.n₀ [] u v C.P) s) [x, x] u v))) := by
  have hq : ((Int.neg C.q : ℤ) : ℝ) = -C.q := Int.cast_neg C.q
  have gS := evalR_gate_pre C.LS u v (fun u v => kerS C u v) s
  have gT := evalR_gate_pre C.LT u v (fun u v => starRHS C.n₀ [] u v C.T) s
  have gP := evalR_gate_pre C.LP u v (fun u v => starRHS C.n₀ [] u v C.P) s
  rw [cutZ]
  simp only [ZPoly.evalR_add, ZPoly.evalR_mul, ZPoly.evalR_smul, evalR_cutA, evalR_cutT,
    evalR_cutP, gS, gT, gP, hq]
  push_cast
  ring

theorem canonFrom_eq_swap_iff {w : List (Fin n)} :
    canonFrom [] w = [0, 1, 1, 0] ↔ ∃ x y, x ≠ y ∧ w = [x, y, y, x] := by
  constructor
  · intro h
    have hl : w.length = 4 := by simpa [length_canonFrom] using congrArg List.length h
    match w, hl with
    | [a, b, c, e], _ =>
      by_cases hab : b = a
      · subst hab
        simp [canonFrom] at h
      by_cases hbc : c = b
      · subst hbc
        by_cases hae : e = a
        · subst hae
          exact ⟨e, c, Ne.symm hab, rfl⟩
        · by_cases hce : e = c
          · subst hce
            simp [canonFrom, hab, Ne.symm hab] at h
          · simp [canonFrom, hab, Ne.symm hab, hae, hce] at h
      · by_cases hac : c = a
        · subst hac
          simp [canonFrom, List.idxOf_cons, hab, Ne.symm hab] at h
        · simp [canonFrom, List.idxOf_cons, hab, hac, hbc] at h
  · rintro ⟨x, y, hxy, rfl⟩
    simp [canonFrom, hxy, Ne.symm hxy]

/-- The sum of the words `A x * A y * A y * A x` with `x ≠ y`. -/
theorem sum_target (h : Valid C n s M) (A : Fin n → Mat d) :
    ∑ w ∈ words (Fin n) M, ZPoly.evalR (coefZ C w) s • wordOp A w =
      ZPoly.evalR C.Q₀ s • (1 : Mat d) - ZPoly.evalR C.Q s •
        ∑ x, ∑ y, if x = y then 0 else A x * A y * A y * A x := by
  have e : ∀ w ∈ words (Fin n) M, ZPoly.evalR (coefZ C w) s • wordOp A w =
      (if w = [] then ZPoly.evalR C.Q₀ s • (1 : Mat d) else 0) -
        ∑ x, ∑ y, if w = [x, y, y, x] then
          (if x = y then 0 else ZPoly.evalR C.Q s • (A x * A y * A y * A x)) else 0 := by
    intro w hw
    have h1 := h.coef w.length (mem_words.mp hw) (canonFrom [] w) (canonFrom_mem w [])
    rw [canonFrom_eq_map, coefZ_map (injOn_idxOf (seen [] w)) C w
      (fun x hx => mem_seen_of_mem w [] hx), ← canonFrom_eq_map] at h1
    have h4 : canonFrom [] w = [] ↔ w = [] := by
      rw [← List.length_eq_zero_iff, length_canonFrom, List.length_eq_zero_iff]
    rw [h1, targetZ]
    simp only [h4]
    by_cases hw0 : w = []
    · subst hw0
      simp
    rw [ite_eq_right hw0, ite_eq_right hw0, zero_sub]
    by_cases hw1 : ∃ x y, x ≠ y ∧ w = [x, y, y, x]
    · rw [ite_eq_left (canonFrom_eq_swap_iff.mpr hw1)]
      obtain ⟨x, y, hxy, rfl⟩ := hw1
      rw [sum_eq_single x, sum_eq_single y]
      · simp [hxy, ZPoly.evalR_smul, wordOp_cons, mul_assoc]
      · intro y' _ hy
        simp [Ne.symm hy]
      · simp
      · intro x' _ hx
        simp [Ne.symm hx]
      · simp
    · rw [ite_eq_right fun h5 => hw1 (canonFrom_eq_swap_iff.mp h5),
        show ZPoly.evalR [] s = 0 from rfl, zero_smul]
      symm
      rw [neg_eq_zero]
      refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
      split_ifs with h5 h6
      · rfl
      · exact absurd ⟨x, y, h6, h5⟩ hw1
      · rfl
  rw [sum_congr rfl e, sum_sub_distrib, sum_ite_eq', ite_eq_left (by simp), sum_comm, smul_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, smul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hM := h.lenT
  rw [sum_ite_eq', ite_eq_left (by simp only [mem_words, List.length_cons, List.length_nil]; omega)]
  split_ifs
  · rw [smul_zero]
  · rfl

/-- **The operator inequality.** -/
theorem Valid.posSemidef (h : Valid C n s M) {A : Fin n → Mat d} (hA : ∀ i, (A i).PosSemidef)
    (hT : (ZPoly.evalR C.sq s • (1 : Mat d) - ∑ x, ∑ y, A x * A y * A y * A x).PosSemidef)
    (hP : (ZPoly.evalR C.cut s • (1 : Mat d) - (C.q : ℝ) • ∑ x, A x * A x).PosSemidef) :
    (ZPoly.evalR C.Q₀ s • (1 : Mat d) - ZPoly.evalR C.Q s •
      ∑ x, ∑ y, if x = y then 0 else A x * A y * A y * A x).PosSemidef := by
  have hs : ∀ i, (A i)ᴴ = A i := fun i => (hA i).isHermitian
  have hS := h.lenS
  have hLA := h.lenA
  have hLT := h.lenT
  have hLP := h.lenP
  have h1 : ∀ w : List (Fin n), ZPoly.evalR (coefZ C w) s =
      ∑ i ∈ range (w.length + 1), ZPoly.evalR (cutZ C (w.take i).reverse (w.drop i)) s := by
    intro w
    rw [coefZ, evalR_sumZ, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [← sum_target h A, sum_congr rfl fun w _ => by rw [h1 w],
    sum_cut_of_support A M (fun u v => ZPoly.evalR (cutZ C u v) s) fun u v huv => ?_]
  swap
  · rw [evalR_cutZ]
    have p0 : ∀ (L : ℕ) (F : List (Fin n) → List (Fin n) → ℝ) (m : List (Fin n)),
        2 * L + m.length ≤ M → pre L F m u v = 0 := fun L F m hm => pre_length hm huv
    rw [p0 _ _ [] (by simpa using hS), p0 _ _ [] (by rw [List.length_nil]; omega),
      p0 _ _ [] (by rw [List.length_nil]; omega),
      sum_eq_zero fun x _ => p0 _ _ [x] (by rw [List.length_singleton]; omega),
      sum_eq_zero fun x _ => sum_eq_zero fun y _ => p0 _ _ [x, y, y, x] (by
        simp only [List.length_cons, List.length_nil]; omega),
      sum_eq_zero fun x _ => p0 _ _ [x, x] (by
        simp only [List.length_cons, List.length_nil]; omega)]
    ring
  have p1 : ∀ (L : ℕ) (F : List (Fin n) → List (Fin n) → ℝ) (m : List (Fin n)),
      2 * L + m.length ≤ M → ∑ u ∈ words (Fin n) M, ∑ v ∈ words (Fin n) M,
        pre L F m u v • wordOp A (u.reverse ++ v) = form A L F (wordOp A m) :=
    fun L F m hm => sum_pre hs F m hm
  have e : ∑ u ∈ words (Fin n) M, ∑ v ∈ words (Fin n) M,
      ZPoly.evalR (cutZ C u v) s • wordOp A (u.reverse ++ v) =
      form A C.LS (fun u v => ZPoly.evalR (kerS C u v) s) 1 +
        (∑ x, form A C.LA (fun u v => ZPoly.evalR (starRHS (C.n₀ - 1) [x] u v C.A) s) (A x) +
          (form A C.LT (fun u v => ZPoly.evalR (starRHS C.n₀ [] u v C.T) s)
              (ZPoly.evalR C.sq s • (1 : Mat d) - ∑ x, ∑ y, A x * A y * A y * A x) +
            form A C.LP (fun u v => ZPoly.evalR (starRHS C.n₀ [] u v C.P) s)
              (ZPoly.evalR C.cut s • (1 : Mat d) - (C.q : ℝ) • ∑ x, A x * A x))) := by
    have w1 : ∀ x, A x = wordOp A [x] := fun x => by simp [wordOp_cons]
    have w2 : ∀ x, A x * A x = wordOp A [x, x] := fun x => by simp [wordOp_cons]
    have w4 : ∀ x y, A x * A y * A y * A x = wordOp A [x, y, y, x] := fun x y => by
      simp [wordOp_cons, mul_assoc]
    have w0 : (1 : Mat d) = wordOp A [] := rfl
    have e2 : ∑ x, form A C.LA (fun u v => ZPoly.evalR (starRHS (C.n₀ - 1) [x] u v C.A) s) (A x) =
        ∑ x, form A C.LA (fun u v => ZPoly.evalR (starRHS (C.n₀ - 1) [x] u v C.A) s)
          (wordOp A [x]) := sum_congr rfl fun x _ => by rw [← w1 x]
    rw [e2]
    simp only [form_sub, form_smul, form_sum, w2, w4, w0]
    rw [← p1 _ _ [] (by simpa using hS), ← p1 _ _ [] (by rw [List.length_nil]; omega),
      ← p1 _ _ [] (by rw [List.length_nil]; omega),
      sum_congr rfl fun x _ => (p1 _ _ [x] (by rw [List.length_singleton]; omega)).symm,
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => (p1 _ _ [x, y, y, x] (by
        simp only [List.length_cons, List.length_nil]; omega)).symm,
      sum_congr rfl fun x _ => (p1 _ _ [x, x] (by
        simp only [List.length_cons, List.length_nil]; omega)).symm]
    have s1 : ∀ f : Fin n → List (Fin n) → List (Fin n) → Mat d,
        ∑ x, ∑ u ∈ words (Fin n) M, ∑ v ∈ words (Fin n) M, f x u v =
          ∑ u ∈ words (Fin n) M, ∑ v ∈ words (Fin n) M, ∑ x, f x u v := fun f =>
      sum_comm.trans (sum_congr rfl fun u _ => sum_comm)
    simp only [s1, smul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [evalR_cutZ]
    simp only [← sum_smul, smul_smul, ← mul_sum, ← sub_smul, ← add_smul]
  rw [e]
  have hp := h.point
  refine (form_kerS_posSemidef h A).add ((Matrix.posSemidef_sum _ fun x _ => ?_).add
    ((form_star_posSemidef A _ List.nodup_nil (by simpa using hp) h.goodT hT).add
      (form_star_posSemidef A _ List.nodup_nil (by simpa using hp) h.goodP hP)))
  refine form_star_posSemidef A _ (List.nodup_singleton x) ?_ h.goodA (hA x)
  rw [List.length_singleton, ← hp]
  push_cast
  ring

end AutoMath.WeakVarK2Pos
