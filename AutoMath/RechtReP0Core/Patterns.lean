module

public import AutoMath.RechtReL7Core.L7Bridge
public import AutoMath.RechtReP0Core.Defs

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Label strings, cut into a prefix and a rest

The checks run over all label strings of a given length. Cutting off a prefix splits them into parts
of moderate size. The functions on lists of natural numbers in `Defs` agree with the functions of
`RechtReL7Core`.
-/

@[expose] public section

namespace AutoMath.RechtReP0Core

open RechtReL7Core

/-! ### Lists of natural numbers -/

theorem eqL_iff : ∀ u v : List ℕ, eqL u v = true ↔ u = v
  | [], [] => by simp [eqL]
  | [], _ :: _ => by simp [eqL]
  | _ :: _, [] => by simp [eqL]
  | a :: u, b :: v => by
    rw [eqL, List.cons.injEq, ← eqL_iff u v]
    by_cases h : a = b
    · simp [h]
    · have h' : Nat.beq a b = false := by
        rw [Bool.eq_false_iff]
        exact fun h1 => h (Nat.eq_of_beq_eq_true h1)
      simp [h, h']

theorem memL_iff (x : ℕ) : ∀ v : List ℕ, memL x v = true ↔ x ∈ v
  | [] => by simp [memL]
  | y :: v => by
    rw [memL, List.mem_cons, ← memL_iff x v]
    by_cases h : x = y
    · simp [h]
    · have h' : Nat.beq x y = false := by
        rw [Bool.eq_false_iff]
        exact fun h1 => h (Nat.eq_of_beq_eq_true h1)
      simp [h, h']

theorem gramL_eq : ∀ X Y : List ℕ, gramL X Y = gramQ X Y
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: X, y :: Y => by
    have hb : Nat.beq x y = decide (x = y) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; exact Nat.beq_refl y⟩
    rw [gramL, gramQ, gramL_eq X Y, hb]
    by_cases h1 : x ∈ Y
    · simp [(memL_iff x Y).mpr h1, h1]
    · have h1' : memL x Y = false := by rwa [Bool.eq_false_iff, ne_eq, memL_iff]
      by_cases h2 : y ∈ X
      · simp [h1', (memL_iff y X).mpr h2, h2]
      · have h2' : memL y X = false := by rwa [Bool.eq_false_iff, ne_eq, memL_iff]
        cases gramQ X Y with
        | none => simp [h1', h2', h1, h2]
        | some q =>
          rw [h1', h2']
          by_cases h : x = y
          · subst h
            simp [h1, h2]
          · simp [h1, h2, h]

/-! ### Prefixes -/

theorem mem_rgsFrom_append (w : List ℕ) (j : ℕ) : ∀ (p : List ℕ) (k : ℕ),
    p ++ w ∈ rgsFrom (p.length + j) k → p ∈ rgsFrom p.length k ∧ w ∈ rgsFrom j (used k p)
  | [], k, h => by simpa [rgsFrom, used] using h
  | x :: p, k, h => by
    rw [List.length_cons, Nat.succ_add, List.cons_append, rgsFrom, List.mem_flatMap] at h
    obtain ⟨y, hy, h⟩ := h
    obtain ⟨z, hz, h⟩ := List.mem_map.mp h
    rw [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mem_rgsFrom_append w j p _ hz
    exact ⟨List.mem_flatMap.mpr ⟨y, hy, List.mem_map_of_mem h1⟩, h2⟩

theorem length_of_mem_rgsFrom : ∀ (n k : ℕ), ∀ w ∈ rgsFrom n k, w.length = n
  | 0, _, w, hw => by simpa [rgsFrom] using hw
  | n + 1, k, w, hw => by
    rw [rgsFrom, List.mem_flatMap] at hw
    obtain ⟨x, -, hx⟩ := hw
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    rw [List.length_cons, length_of_mem_rgsFrom n _ z hz]

theorem starPre_append {t : IntTree} {D : ZPoly} {ls : List Lev} {n₀ : ℤ} {h j : ℕ}
    {us vs : List (List ℕ)} (h1 : starPre t D ls n₀ h j us = true)
    (h2 : starPre t D ls n₀ h j vs = true) : starPre t D ls n₀ h j (us ++ vs) = true := by
  rw [starPre, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

theorem wordsPre_append {t₀ t₁ : IntTree} {L m k : ℕ} {Q R : ZPoly} {us vs : List (List ℕ)}
    (h1 : wordsPre t₀ t₁ L m Q R k us = true) (h2 : wordsPre t₀ t₁ L m Q R k vs = true) :
    wordsPre t₀ t₁ L m Q R k (us ++ vs) = true := by
  rw [wordsPre, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

/-- The frame identity for one first word follows from the checks on second words cut by a
prefix. -/
theorem starPre_of_prefix {t : IntTree} {D : ZPoly} {ls : List Lev} {n₀ : ℤ} {h : ℕ} {u : List ℕ}
    (i k : ℕ) {ps : List (List ℕ)} (H : starSuf t D ls n₀ h u k ps = true)
    (hps : rgsFrom i (used h u) = ps) : starPre t D ls n₀ h (i + k) [u] = true := by
  subst hps
  rw [starPre, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true]
  intro v hv
  have e : (v.take i).length = i := by
    rw [List.length_take, length_of_mem_rgsFrom _ _ v hv]
    omega
  have hv2 : v.take i ++ v.drop i ∈ rgsFrom ((v.take i).length + k) (used h u) := by
    rwa [e, List.take_append_drop]
  obtain ⟨h1, h2⟩ := mem_rgsFrom_append _ _ _ _ hv2
  rw [e] at h1
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp H _ h1) _ h2
  rwa [List.take_append_drop] at h3

theorem starSuf_append {t : IntTree} {D : ZPoly} {ls : List Lev} {n₀ : ℤ} {h k : ℕ} {u : List ℕ}
    {us vs : List (List ℕ)} (h1 : starSuf t D ls n₀ h u k us = true)
    (h2 : starSuf t D ls n₀ h u k vs = true) : starSuf t D ls n₀ h u k (us ++ vs) = true := by
  rw [starSuf, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

/-- A check may be split along any permutation of the list of first words. -/
theorem starPre_perm {t : IntTree} {D : ZPoly} {ls : List Lev} {n₀ : ℤ} {h j : ℕ}
    {us vs : List (List ℕ)} (h1 : starPre t D ls n₀ h j us = true) (hp : us.isPerm vs = true) :
    starPre t D ls n₀ h j vs = true := by
  rw [starPre, List.all_eq_true] at h1 ⊢
  exact fun u hu => h1 u ((List.isPerm_iff.mp hp).mem_iff.mpr hu)

/-- The word identity for the label strings of length `i + k` follows from the check with prefixes
of length `i`. -/
theorem words_of_prefix {t₀ t₁ : IntTree} {L m : ℕ} {Q R : ZPoly} (i k : ℕ)
    {ps : List (List ℕ)} (h : wordsPre t₀ t₁ L m Q R k ps = true) (hps : rgsFrom i 0 = ps) :
    wordsAll t₀ t₁ L m Q R (allRGS (i + k)) = true := by
  subst hps
  rw [wordsAll, List.all_eq_true]
  intro w hw
  rw [allRGS] at hw
  have hw1 := length_of_mem_rgsFrom _ _ w hw
  have e : (w.take i).length = i := by rw [List.length_take]; omega
  have hw2 : w.take i ++ w.drop i ∈ rgsFrom ((w.take i).length + k) 0 := by
    rwa [e, List.take_append_drop]
  obtain ⟨h1, h2⟩ := mem_rgsFrom_append _ _ _ _ hw2
  rw [e] at h1
  rw [wordsPre, List.all_eq_true] at h
  have h3 := List.all_eq_true.mp (h _ h1) _ h2
  rwa [List.take_append_drop] at h3

/-- The frame identity on label strings gives a statement on all pairs of words. -/
theorem starP_words {γ : Type*} [DecidableEq γ] {t : IntTree} {D : ZPoly} {ls : List Lev} {n₀ : ℤ}
    {b : List γ} {L : ℕ} (hb : b.Nodup) (h : StarP t D ls n₀ b.length L) {u v : List γ}
    (hu : u.length ≤ L) (hv : v.length ≤ L) (s : ℝ) : ∃ (f : γ → ℕ) (A : Set γ), A.InjOn f ∧
      (∀ x ∈ b, x ∈ A) ∧ (∀ x ∈ u, x ∈ A) ∧ (∀ x ∈ v, x ∈ A) ∧ b.map f = List.range b.length ∧
      ZPoly.evalR D s * ZPoly.evalR (kval t b u v) s =
        ZPoly.evalR (levRHS (n₀ - Int.ofNat b.length) (canonFrom (List.range b.length) (u.map f))
          (canonFrom (List.range b.length) (v.map f)) (u.map f) (v.map f) ls) s := by
  obtain ⟨f, A, hf, hbA, huA, hvA, hbf, hw⟩ := kval_eq_labels hb u v
  refine ⟨f, A, hf, hbA, huA, hvA, hbf, ?_⟩
  have hmem : u.map f ++ v.map f ∈ rgsFrom ((u.map f).length + v.length) b.length := by
    rw [← List.map_append, hw, List.length_map, ← List.length_append]
    exact canonFrom_mem _ _
  obtain ⟨h1, h2⟩ := mem_rgsFrom_append _ _ _ _ hmem
  rw [List.length_map] at h1
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (h u.length hu v.length hv) _ h1) _ h2
  have h4 := ZPoly.eqv_sound _ _ s h3
  rw [← hbf, kval_map hf t b u v hbA huA hvA] at h4
  rw [← hbf, ← ZPoly.evalR_mul]
  exact h4

end AutoMath.RechtReP0Core
