module

public import AutoMath.RechtReP0Core.Perm

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The table of a level and the families of its shapes

The function `levRHS` sums over slots and permutations with the entries of a table. The function
`starRHS` of `RechtReL7Core` sums over all pairs of features and all pairs of their terms. If the
table agrees with the matrices of the shapes, both have the same values.
-/

@[expose] public section

open Finset

namespace AutoMath.RechtReP0Core

open RechtReL7Core

/-! ### The sorted sums -/

theorem evalR_nil (s : ℝ) : ZPoly.evalR [] s = 0 := rfl

theorem gramQ_le {β : Type*} [DecidableEq β] : ∀ (X Y : List β) (q : ℕ),
    gramQ X Y = some q → q ≤ X.length
  | [], [], q, h => by simp_all [gramQ]
  | [], _ :: _, _, h => by simp [gramQ] at h
  | _ :: _, [], _, h => by simp [gramQ] at h
  | x :: X, y :: Y, q, h => by
    by_cases hc : x ∈ Y ∨ y ∈ X
    · simp [gramQ, hc] at h
    cases hq : gramQ X Y with
    | none => simp [gramQ, hq] at h
    | some r =>
      have ih := gramQ_le X Y r hq
      simp only [gramQ, hc, hq, ite_false, Option.some.injEq] at h
      rw [List.length_cons]
      split_ifs at h <;> omega

theorem gramZ_eq_gramP {a : ℤ} {X Y : List ℕ} {q : ℕ} (h : gramQ X Y = some q) :
    gramZ a X Y = gramP a X.length q := by
  rw [gramZ, h, gramP]

theorem length_addAt (x : ZPoly) : ∀ (q : ℕ) (acc : List ZPoly),
    (addAt x q acc).length = acc.length
  | _, [] => by simp [addAt]
  | 0, _ :: _ => rfl
  | q + 1, p :: ps => by rw [addAt, List.length_cons, length_addAt x q ps, List.length_cons]

theorem evalR_gsum_addAt (a : ℤ) (c : ℕ) (x : ZPoly) (s : ℝ) : ∀ (q r : ℕ) (acc : List ZPoly),
    q < acc.length → ZPoly.evalR (gsum a c r (addAt x q acc)) s =
      ZPoly.evalR x s * ZPoly.evalR (gramP a c (r + q)) s + ZPoly.evalR (gsum a c r acc) s
  | _, _, [], h => by simp at h
  | 0, r, p :: ps, _ => by
    simp only [addAt, gsum, ZPoly.evalR_add, ZPoly.evalR_mul, Nat.add_zero]
    ring
  | q + 1, r, p :: ps, h => by
    rw [addAt, gsum, gsum, ZPoly.evalR_add, ZPoly.evalR_add,
      evalR_gsum_addAt a c x s q (r + 1) ps (by simpa using h),
      show r + 1 + q = r + (q + 1) by omega]
    exact add_left_comm _ _ _

theorem evalR_gsum_replicate (a : ℤ) (c : ℕ) (s : ℝ) : ∀ k r : ℕ,
    ZPoly.evalR (gsum a c r (List.replicate k [])) s = 0
  | 0, _ => rfl
  | k + 1, r => by
    rw [List.replicate_succ, gsum, ZPoly.evalR_add, ZPoly.evalR_mul, evalR_nil, mul_zero,
      zero_add, evalR_gsum_replicate a c s k (r + 1)]

/-- The value of the Gram polynomial of two position lists. -/
noncomputable def gval (a : ℤ) (s : ℝ) (X Y : List ℕ) : ℝ := ZPoly.evalR (gramZ a X Y) s

theorem cellAcc_eq (a : ℤ) (s : ℝ) (X Y : List ℕ) : ∀ (ps : List (List ℕ)) (xs acc : List ZPoly),
    X.length < acc.length → (cellAcc X Y ps xs acc).length = acc.length ∧
      ZPoly.evalR (gsum a X.length 0 (cellAcc X Y ps xs acc)) s =
        ∑ k ∈ range ps.length, ZPoly.evalR (xs.getD k []) s * gval a s X (pick Y (ps.getD k [])) +
          ZPoly.evalR (gsum a X.length 0 acc) s
  | [], _, _, _ => by simp [cellAcc]
  | _ :: _, [], _, _ => by simp [cellAcc]
  | τ :: ps, x :: xs, acc, h => by
    rw [cellAcc, gramL_eq, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    cases hq : gramQ X (pick Y τ) with
    | none =>
      obtain ⟨h1, h2⟩ := cellAcc_eq a s X Y ps xs acc h
      refine ⟨h1, h2.trans ?_⟩
      have h3 : gval a s X (pick Y τ) = 0 := by
        rw [gval, gramZ, hq]
        rfl
      rw [h3, mul_zero, add_zero]
    | some q =>
      have hl := length_addAt x q acc
      obtain ⟨h1, h2⟩ := cellAcc_eq a s X Y ps xs (addAt x q acc) (hl.symm ▸ h)
      refine ⟨h1.trans hl, h2.trans ?_⟩
      rw [evalR_gsum_addAt a _ x s q 0 acc ((gramQ_le _ _ _ hq).trans_lt h), gval,
        gramZ_eq_gramP hq, Nat.zero_add]
      ring

/-- The contribution of two slots. -/
noncomputable def slotVal (a : ℤ) (s : ℝ) (pv v X : List ℕ) (ps : List (List ℕ)) (g : Slot)
    (x : List ZPoly) : ℝ :=
  if g.1 = pv then ∑ k ∈ range ps.length,
    ZPoly.evalR (x.getD k []) s * gval a s X (pick (pick v g.2) (ps.getD k [])) else 0

theorem rowAcc_eq (a : ℤ) (s : ℝ) (pv v X : List ℕ) (ps : List (List ℕ)) :
    ∀ (gs : List Slot) (xs : List (List ZPoly)) (acc : List ZPoly), X.length < acc.length →
      (rowAcc pv v X ps gs xs acc).length = acc.length ∧
      ZPoly.evalR (gsum a X.length 0 (rowAcc pv v X ps gs xs acc)) s =
        ∑ j ∈ range gs.length, slotVal a s pv v X ps (gs.getD j ([], [])) (xs.getD j []) +
          ZPoly.evalR (gsum a X.length 0 acc) s
  | [], _, _, _ => by simp [rowAcc]
  | _ :: _, [], _, _ => by simp [rowAcc, slotVal]
  | g :: gs, x :: xs, acc, h => by
    rw [rowAcc, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    by_cases hg : g.1 = pv
    · rw [(eqL_iff _ _).mpr hg, Bool.cond_true]
      obtain ⟨h1, h2⟩ := cellAcc_eq a s X (pick v g.2) ps x acc h
      obtain ⟨h3, h4⟩ := rowAcc_eq a s pv v X ps gs xs _ (h1.symm ▸ h)
      refine ⟨h3.trans h1, h4.trans ?_⟩
      rw [h2, slotVal, ite_eq_left hg]
      ring
    · have hg' : eqL g.1 pv = false := by rwa [Bool.eq_false_iff, ne_eq, eqL_iff]
      rw [hg', Bool.cond_false]
      obtain ⟨h3, h4⟩ := rowAcc_eq a s pv v X ps gs xs acc h
      refine ⟨h3, h4.trans ?_⟩
      rw [slotVal, ite_eq_right hg, add_zero]

theorem matAcc_eq (a : ℤ) (s : ℝ) {c : ℕ} (pu pv u v : List ℕ) (ps : List (List ℕ))
    (gs : List Slot) : ∀ (fs : List Slot) (rs : List (List (List ZPoly))) (acc : List ZPoly),
      c < acc.length → (∀ f ∈ fs, f.1 = pu → (pick u f.2).length = c) →
      (matAcc pu pv u v ps gs fs rs acc).length = acc.length ∧
      ZPoly.evalR (gsum a c 0 (matAcc pu pv u v ps gs fs rs acc)) s =
        ∑ i ∈ range fs.length, (if (fs.getD i ([], [])).1 = pu then ∑ j ∈ range gs.length,
          slotVal a s pv v (pick u (fs.getD i ([], [])).2) ps (gs.getD j ([], []))
            ((rs.getD i []).getD j []) else 0) +
          ZPoly.evalR (gsum a c 0 acc) s
  | [], _, _, _, _ => by simp [matAcc]
  | _ :: _, [], _, _, _ => by simp [matAcc, slotVal]
  | f :: fs, r :: rs, acc, h, hf => by
    rw [List.forall_mem_cons] at hf
    rw [matAcc, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    by_cases hg : f.1 = pu
    · have hc := hf.1 hg
      rw [(eqL_iff _ _).mpr hg, Bool.cond_true]
      obtain ⟨h1, h2⟩ := rowAcc_eq a s pv v (pick u f.2) ps gs r acc (hc.symm ▸ h)
      obtain ⟨h3, h4⟩ := matAcc_eq a s pu pv u v ps gs fs rs _ (h1.symm ▸ h) hf.2
      refine ⟨h3.trans h1, h4.trans ?_⟩
      rw [hc] at h2
      rw [h2, ite_eq_left hg]
      ring
    · have hg' : eqL f.1 pu = false := by rwa [Bool.eq_false_iff, ne_eq, eqL_iff]
      rw [hg', Bool.cond_false]
      obtain ⟨h3, h4⟩ := matAcc_eq a s pu pv u v ps gs fs rs acc h hf.2
      refine ⟨h3, h4.trans ?_⟩
      rw [ite_eq_right hg, add_zero]

/-! ### The features of a shape -/

theorem evalR_termZ_eq (a : ℤ) (s : ℝ) (X v S : List ℕ) : ∀ g : List (ℤ × List ℕ),
    ZPoly.evalR (termZ a X v (g.map fun t => (t.1, pick S t.2))) s =
      (g.map fun r => (r.1 : ℝ) * gval a s X (pick v (pick S r.2))).sum
  | [] => rfl
  | r :: g => by
    rw [List.map_cons, termZ, ZPoly.evalR_add, ZPoly.evalR_smul, evalR_termZ_eq a s X v S g,
      List.map_cons, List.sum_cons, gval]

theorem evalR_termsZ_eq (a : ℤ) (s : ℝ) (u v S S' : List ℕ) (gb : List (ℤ × List ℕ)) :
    ∀ ga : List (ℤ × List ℕ),
    ZPoly.evalR (termsZ a u v (gb.map fun t => (t.1, pick S' t.2))
        (ga.map fun t => (t.1, pick S t.2))) s =
      dsum ga gb fun t r => gval a s (pick u (pick S t)) (pick v (pick S' r))
  | [] => rfl
  | t :: ga => by
    rw [List.map_cons, termsZ, ZPoly.evalR_add, ZPoly.evalR_smul,
      evalR_termsZ_eq a s u v S S' gb ga, evalR_termZ_eq, dsum, dsum, List.map_cons, List.sum_cons,
      ← List.sum_map_mul_left]
    simp only [mul_assoc]

theorem wsum_eq_sum (V : List ℕ → ℝ) : ∀ (ps : List (List ℕ)) (ws : List ℤ),
    wsum V ps ws = ∑ k ∈ range ps.length, ((ws.getD k 0 : ℤ) : ℝ) * V (ps.getD k [])
  | [], _ => rfl
  | _ :: _, [] => by simp [wsum]
  | p :: ps, w :: ws => by
    rw [wsum, wsum_eq_sum V ps ws, List.length_cons, sum_range_succ', add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]

theorem dsum_congr {ga gb : List (ℤ × List ℕ)} {H H' : List ℕ → List ℕ → ℝ}
    (h : ∀ t ∈ ga, ∀ r ∈ gb, H t.2 r.2 = H' t.2 r.2) : dsum ga gb H = dsum ga gb H' := by
  unfold dsum
  congr 1
  refine List.map_congr_left fun t ht => ?_
  congr 1
  exact List.map_congr_left fun r hr => by rw [h t ht r hr]

/-- The Gram polynomial of two features in terms of the weights of the shape. -/
theorem evalR_termsZ_shape {S : Shape} {ps : List (List ℕ)} (hS : S.ok ps = true) (a : ℤ) (s : ℝ)
    {u v P P' : List ℕ} (hP : P.length = S.c) (hP' : P'.length = S.c) (hu : ∀ i ∈ P, i < u.length)
    (hv : ∀ i ∈ P', i < v.length) {i j : ℕ} (hi : i < S.gens.length) (hj : j < S.gens.length) :
    ZPoly.evalR (termsZ a u v ((S.gens.getD j []).map fun t => (t.1, pick P' t.2))
        ((S.gens.getD i []).map fun t => (t.1, pick P t.2))) s =
      ∑ k ∈ range ps.length, ((((S.W.getD i []).getD j []).getD k 0 : ℤ) : ℝ) *
        gval a s (pick u P) (pick (pick v P') (ps.getD k [])) := by
  simp only [Shape.ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hS
  obtain ⟨h1, h2⟩ := hS
  obtain ⟨h3, h4⟩ := h2 i hi j hj
  have hg : ∀ k < S.gens.length, ∀ t ∈ S.gens.getD k [], posOk S.c t.2 = true := by
    intro k hk t ht
    refine h1 (S.gens.getD k []) ?_ t ht
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk
  rw [← h4, ← wsum_eq_sum (fun τ => gval a s (pick u P) (pick (pick v P') τ)), wsum_weightTab,
    evalR_termsZ_eq]
  · refine dsum_congr fun t ht r hr => ?_
    have ht' := hg i hi t ht
    have hr' := hg j hj r hr
    rw [gval, gval, ← gramZ_relPos a (h3 t ht r hr) ht' hr' (by rw [length_pick hu, hP])
      (by rw [length_pick hv, hP']), pick_pick hu, pick_pick hv]
    · rw [hP']
      exact (posOk_iff.mp hr').2
    · rw [hP]
      exact (posOk_iff.mp ht').2
  · intro t ht r hr
    have h5 := h3 t ht r hr
    rw [relOk, Bool.and_eq_true] at h5
    exact h5.1

theorem sum_range_mul_eq {M : Type*} [AddCommMonoid M] (f : ℕ) (g : ℕ → M) : ∀ m : ℕ,
    ∑ k ∈ range (m * f), g k = ∑ i ∈ range m, ∑ x ∈ range f, g (i * f + x)
  | 0 => by simp
  | m + 1 => by rw [Nat.succ_mul, sum_range_add, sum_range_mul_eq f g m, sum_range_succ]

theorem getElem_mkFeats (sl : List Slot) (gens : List (List (ℤ × List ℕ))) (k : ℕ)
    (hk : k < (mkFeats sl gens).length) : (mkFeats sl gens)[k] =
      mkFeat (sl.getD (k / gens.length) ([], [])) (gens.getD (k % gens.length) []) := by
  simp [mkFeats]

/-- The contribution of one shape, summed over the pairs of slots. -/
theorem evalR_matZ_shape {c : ℕ} {S : Shape} {sl : List Slot} {ps : List (List ℕ)} (hc : S.c = c)
    (hS : S.ok ps = true) (hsl : slotsOk c sl = true) (a : ℤ) (s : ℝ) (b u v : List ℕ) (M : PMat) :
    ZPoly.evalR (matZ a (canonFrom b u) (canonFrom b v) u v (mkFeats sl S.gens) (mkFeats sl S.gens)
        M) s =
      ∑ i ∈ range sl.length, ∑ j ∈ range sl.length,
        if (sl.getD i ([], [])).1 = canonFrom b u ∧ (sl.getD j ([], [])).1 = canonFrom b v then
          ∑ k ∈ range ps.length, (∑ x ∈ range S.gens.length, ∑ y ∈ range S.gens.length,
            ((((S.W.getD x []).getD y []).getD k 0 : ℤ) : ℝ) *
              ZPoly.evalR (pentry M (i * S.gens.length + x) (j * S.gens.length + y)) s) *
            gval a s (pick u (sl.getD i ([], [])).2)
              (pick (pick v (sl.getD j ([], [])).2) (ps.getD k [])) else 0 := by
  subst hc
  set f := S.gens.length with hf
  let G : ℕ → ℕ → ℝ := fun i j => ZPoly.evalR (pentry M i j) s *
    ZPoly.evalR (Egram a b u v (mkFeat (sl.getD (i / f) ([], [])) (S.gens.getD (i % f) []))
      (mkFeat (sl.getD (j / f) ([], [])) (S.gens.getD (j % f) []))) s
  have hl : (mkFeats sl S.gens).length = sl.length * f := by simp [mkFeats, hf]
  have e1 : ZPoly.evalR (matZ a (canonFrom b u) (canonFrom b v) u v (mkFeats sl S.gens)
      (mkFeats sl S.gens) M) s =
      ∑ i ∈ range (sl.length * f), ∑ j ∈ range (sl.length * f), G i j := by
    rw [evalR_matZ, ← hl, Finset.sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [Fin.getElem_fin, Fin.getElem_fin, getElem_mkFeats, getElem_mkFeats]
  have hslot : ∀ i < sl.length, ∀ w : List ℕ, (sl.getD i ([], [])).1 = canonFrom b w →
      (sl.getD i ([], [])).2.length = S.c ∧ ∀ p ∈ (sl.getD i ([], [])).2, p < w.length := by
    intro i hi w hw
    have h1 := List.all_eq_true.mp hsl (sl.getD i ([], [])) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      exact List.getElem_mem hi)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
    refine ⟨h1.1, fun p hp => ?_⟩
    have h2 := h1.2 p hp
    rwa [Nat.blt_eq, hw, length_canonFrom] at h2
  rw [e1, sum_range_mul_eq]
  refine sum_congr rfl fun i hi => ?_
  simp only [sum_range_mul_eq f _ sl.length]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  have divMod : ∀ i x, x < f → (i * f + x) / f = i ∧ (i * f + x) % f = x := by
    intro i x hx
    have h0 : 0 < f := Nat.zero_lt_of_lt hx
    rw [add_comm, Nat.add_mul_div_right _ _ h0, Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hx,
      Nat.mod_eq_of_lt hx, zero_add]
    exact ⟨rfl, rfl⟩
  have hG : ∀ x < f, ∀ y < f, G (i * f + x) (j * f + y) =
      ZPoly.evalR (pentry M (i * f + x) (j * f + y)) s *
        ZPoly.evalR (Egram a b u v (mkFeat (sl.getD i ([], [])) (S.gens.getD x []))
          (mkFeat (sl.getD j ([], [])) (S.gens.getD y []))) s := by
    intro x hx y hy
    simp only [G]
    rw [(divMod i x hx).1, (divMod i x hx).2, (divMod j y hy).1, (divMod j y hy).2]
  rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
    hG x (mem_range.mp hx) y (mem_range.mp hy)]
  split_ifs with h
  · obtain ⟨p1, p2⟩ := hslot i hi u h.1
    obtain ⟨q1, q2⟩ := hslot j hj v h.2
    have e2 : ∀ x ∈ range f, ∀ y ∈ range f, ZPoly.evalR (Egram a b u v
        (mkFeat (sl.getD i ([], [])) (S.gens.getD x []))
          (mkFeat (sl.getD j ([], [])) (S.gens.getD y []))) s =
        ∑ k ∈ range ps.length, ((((S.W.getD x []).getD y []).getD k 0 : ℤ) : ℝ) *
          gval a s (pick u (sl.getD i ([], [])).2)
            (pick (pick v (sl.getD j ([], [])).2) (ps.getD k [])) := by
      intro x hx y hy
      rw [Egram, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
      exact evalR_termsZ_shape hS a s p1 q1 p2 q2 (mem_range.mp hx) (mem_range.mp hy)
    rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [e2 x hx y hy, mul_sum]]
    simp only [sum_mul]
    rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  · refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    rw [Egram, ite_eq_right fun h' => h ⟨h'.1.symm, h'.2.symm⟩, evalR_nil, mul_zero]

end AutoMath.RechtReP0Core
