module

public import AutoMath.RechtReP0Core.Patterns

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Permuting two position lists at the same time

The Gram polynomial of two position lists depends only on the pairs of letters at equal places, and
not on their order. A double sum over two elements of the group algebra is therefore a single sum
over permutations, with the integer weights of `weightTab`.
-/

@[expose] public section

open Finset

namespace AutoMath.RechtReP0Core

open RechtReL7Core

/-- The value of `gramQ` does not depend on the order of the pairs. -/
theorem gramQ_perm {β : Type*} [DecidableEq β] {l l' : List (β × β)} (h : l.Perm l') :
    gramQ (l.map Prod.fst) (l.map Prod.snd) = gramQ (l'.map Prod.fst) (l'.map Prod.snd) := by
  induction h with
  | nil => rfl
  | cons p h ih =>
    simp only [List.map_cons, gramQ, ih, (h.map Prod.fst).mem_iff, (h.map Prod.snd).mem_iff]
  | swap p q l =>
    obtain ⟨x, y⟩ := p
    obtain ⟨z, w⟩ := q
    simp only [List.map_cons, gramQ, List.mem_cons]
    generalize l.map Prod.fst = X
    generalize l.map Prod.snd = Y
    cases gramQ X Y with
    | none => split_ifs <;> rfl
    | some r =>
      by_cases h1 : x ∈ Y <;> by_cases h2 : y ∈ X <;> by_cases h3 : z ∈ Y <;>
        by_cases h4 : w ∈ X <;> by_cases h5 : x = w <;> by_cases h6 : z = y <;>
        by_cases h7 : x = y <;> by_cases h8 : z = w <;> simp_all [eq_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem pick_eq_map (X : List ℕ) : ∀ t : List ℕ, (∀ i ∈ t, i < X.length) →
    pick X t = t.map fun i => X.getD i 0
  | [], _ => rfl
  | i :: t, h => by
    rw [List.forall_mem_cons] at h
    rw [pick, pick_eq_map X t h.2, List.getElem?_eq_getElem h.1]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1]

theorem pick_range (X : List ℕ) : pick X (List.range X.length) = X := by
  rw [pick_eq_map X _ fun i hi => List.mem_range.mp hi]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem length_pick {X t : List ℕ} (h : ∀ i ∈ t, i < X.length) : (pick X t).length = t.length := by
  rw [pick_eq_map X t h, List.length_map]

theorem pick_pick {u S t : List ℕ} (hS : ∀ i ∈ S, i < u.length) (ht : ∀ i ∈ t, i < S.length) :
    pick u (pick S t) = pick (pick u S) t := by
  have h1 : ∀ i ∈ pick S t, i < u.length := fun i hi => hS i (mem_of_mem_pick t hi)
  have h2 : ∀ i ∈ t, i < (pick u S).length := fun i hi => by rw [length_pick hS]; exact ht i hi
  rw [pick_eq_map u _ h1, pick_eq_map S t ht, pick_eq_map _ t h2, pick_eq_map u S hS, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (ht i hi)]

theorem posOk_iff {c : ℕ} {t : List ℕ} :
    posOk c t = true ↔ t.length = c ∧ ∀ i ∈ t, i < c := by
  simp only [posOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  exact and_congr_right fun _ => forall₂_congr fun _ _ => by rw [Nat.blt_eq]

theorem posOk_relPos {c : ℕ} (t : List ℕ) {r : List ℕ} (hr : posOk c r = true) :
    posOk c (relPos c t r) = true := by
  rw [posOk_iff] at hr ⊢
  refine ⟨by simp [relPos], fun i hi => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have hc : 0 < c := Nat.zero_lt_of_lt (List.mem_range.mp hj)
  rw [List.getD_eq_getElem?_getD]
  cases h : r[t.idxOf j]? with
  | none => simpa using hc
  | some x => simpa using hr.2 x (List.mem_of_getElem? h)

/-- The Gram polynomial of two permuted position lists. -/
theorem gramZ_relPos {c : ℕ} {ps : List (List ℕ)} {t r X Y : List ℕ} (a : ℤ)
    (h : relOk c ps t r = true) (ht : posOk c t = true) (hr : posOk c r = true)
    (hX : X.length = c) (hY : Y.length = c) :
    gramZ a (pick X t) (pick Y r) = gramZ a X (pick Y (relPos c t r)) := by
  simp only [relOk, Bool.and_eq_true] at h
  have hq := posOk_relPos t hr
  rw [posOk_iff] at ht hr hq
  have hp := (List.isPerm_iff.mp h.2).map fun p : ℕ × ℕ => (X.getD p.1 0, Y.getD p.2 0)
  have e : ∀ t r : List ℕ, t.length = c → r.length = c → (∀ i ∈ t, i < c) → (∀ i ∈ r, i < c) →
      ((List.zip t r).map fun p : ℕ × ℕ => (X.getD p.1 0, Y.getD p.2 0)).map Prod.fst = pick X t ∧
      ((List.zip t r).map fun p : ℕ × ℕ => (X.getD p.1 0, Y.getD p.2 0)).map Prod.snd =
        pick Y r := by
    intro t r h1 h2 h3 h4
    rw [pick_eq_map X t (by rwa [hX]), pick_eq_map Y r (by rwa [hY])]
    constructor
    · conv_rhs => rw [← List.map_fst_zip (l₁ := t) (l₂ := r) (by omega)]
      simp only [List.map_map]
      rfl
    · conv_rhs => rw [← List.map_snd_zip (l₁ := t) (l₂ := r) (by omega)]
      simp only [List.map_map]
      rfl
  have hg := gramQ_perm hp
  obtain ⟨e1, e2⟩ := e t r ht.1 hr.1 ht.2 hr.2
  obtain ⟨e3, e4⟩ := e (List.range c) (relPos c t r) (by simp) hq.1
    (fun i hi => List.mem_range.mp hi) hq.2
  rw [e1, e2, e3, e4] at hg
  have hXX : pick X (List.range c) = X := by rw [← hX, pick_range]
  rw [hXX] at hg
  rw [gramZ, gramZ, hg, length_pick (by rw [hX]; exact ht.2), ht.1, hX]

/-! ### Weighted sums -/

/-- The sum of `w k * V (ps k)`. -/
def wsum (V : List ℕ → ℝ) : List (List ℕ) → List ℤ → ℝ
  | p :: ps, w :: ws => w * V p + wsum V ps ws
  | [], _ => 0
  | _ :: _, [] => 0

theorem wsum_zero (V : List ℕ → ℝ) : ∀ ps : List (List ℕ), wsum V ps (ps.map fun _ => 0) = 0
  | [] => rfl
  | p :: ps => by rw [List.map_cons, wsum, wsum_zero V ps, Int.cast_zero, zero_mul, zero_add]

theorem length_addW (z : ℤ) (τ : List ℕ) : ∀ (ps : List (List ℕ)) (ws : List ℤ),
    ps.length = ws.length → (addW z τ ps ws).length = ws.length
  | [], ws, _ => by simp [addW]
  | _ :: _, [], h => by simp at h
  | p :: ps, w :: ws, h => by
    have ih := length_addW z τ ps ws (by simpa using h)
    rw [addW]
    cases eqL p τ <;> simp [ih]

theorem wsum_addW (V : List ℕ → ℝ) (z : ℤ) (τ : List ℕ) : ∀ (ps : List (List ℕ)) (ws : List ℤ),
    ps.length = ws.length → ps.any (eqL · τ) = true →
      wsum V ps (addW z τ ps ws) = z * V τ + wsum V ps ws
  | [], _, _, h => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | p :: ps, w :: ws, hl, h => by
    rw [addW]
    cases hp : eqL p τ with
    | true =>
      have e : ((Int.add z w : ℤ) : ℝ) = z + w := Int.cast_add z w
      rw [Bool.cond_true, wsum, wsum, e, (eqL_iff p τ).mp hp]
      ring
    | false =>
      rw [List.any_cons, hp, Bool.false_or] at h
      rw [Bool.cond_false, wsum, wsum, wsum_addW V z τ ps ws (by simpa using hl) h]
      ring

/-- A double sum over two elements of the group algebra. -/
def dsum (ga gb : List (ℤ × List ℕ)) (H : List ℕ → List ℕ → ℝ) : ℝ :=
  (ga.map fun t => (gb.map fun r => (t.1 * r.1 : ℝ) * H t.2 r.2).sum).sum

theorem wsum_weightTab (V : List ℕ → ℝ) (c : ℕ) (ps : List (List ℕ)) (ga gb : List (ℤ × List ℕ))
    (h : ∀ t ∈ ga, ∀ r ∈ gb, ps.any (eqL · (relPos c t.2 r.2)) = true) :
    wsum V ps (weightTab c ps ga gb) = dsum ga gb fun t r => V (relPos c t r) := by
  have inner : ∀ (t : ℤ × List ℕ) (acc : List ℤ), ps.length = acc.length → ∀ gb : List (ℤ × List ℕ),
      (∀ r ∈ gb, ps.any (eqL · (relPos c t.2 r.2)) = true) →
      (gb.foldr (fun r acc => addW (Int.mul t.1 r.1) (relPos c t.2 r.2) ps acc) acc).length =
          ps.length ∧
        wsum V ps (gb.foldr (fun r acc => addW (Int.mul t.1 r.1) (relPos c t.2 r.2) ps acc) acc) =
          (gb.map fun r => (t.1 * r.1 : ℝ) * V (relPos c t.2 r.2)).sum + wsum V ps acc := by
    intro t acc hacc gb
    induction gb with
    | nil => intro _; simp [hacc]
    | cons r gb ih =>
      intro hgb
      rw [List.forall_mem_cons] at hgb
      obtain ⟨h1, h2⟩ := ih hgb.2
      have e : ((Int.mul t.1 r.1 : ℤ) : ℝ) = t.1 * r.1 := Int.cast_mul t.1 r.1
      rw [List.foldr_cons]
      refine ⟨(length_addW _ _ _ _ h1.symm).trans h1, ?_⟩
      rw [wsum_addW V _ _ _ _ h1.symm hgb.1, h2, e, List.map_cons, List.sum_cons]
      ring
  have outer : ∀ ga : List (ℤ × List ℕ),
      (∀ t ∈ ga, ∀ r ∈ gb, ps.any (eqL · (relPos c t.2 r.2)) = true) →
      (weightTab c ps ga gb).length = ps.length ∧
        wsum V ps (weightTab c ps ga gb) = dsum ga gb fun t r => V (relPos c t r) := by
    intro ga
    induction ga with
    | nil =>
      intro _
      exact ⟨by simp [weightTab], (wsum_zero V ps).trans (by simp [dsum])⟩
    | cons t ga ih =>
      intro hga
      rw [List.forall_mem_cons] at hga
      obtain ⟨h1, h2⟩ := ih hga.2
      obtain ⟨h3, h4⟩ := inner t _ h1.symm gb hga.1
      refine ⟨h3, h4.trans ?_⟩
      rw [h2, dsum, dsum, List.map_cons, List.sum_cons]
  exact (outer ga h).2

end AutoMath.RechtReP0Core
