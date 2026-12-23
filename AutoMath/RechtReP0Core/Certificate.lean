module

public import AutoMath.RechtReL7Core.Certificate
public import AutoMath.RechtReP0Core.Level

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# From a certificate on words without repeated letters to the operator inequality

`P0Cert m n₀ L σ` collects the data and the finite checks for the inequality
`0 ≤ 1 + σ • distinctMean m A` for all `n ≥ n₀`, where `σ` is `1` or `-1`. The frame identity is
given by tables. Every table comes from families of features in the sense of `RechtReL7Core`, so the
frame bridge applies.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix

namespace AutoMath.RechtReP0Core

open RechtReL7Core

/-- The checks on one level, with `h` marked letters and for `n ≥ n₀`. -/
structure LevOk (h n₀ : ℕ) (l : Lev) (Bs : List Blk) : Prop where
  slots : slotsOk l.c l.slots = true
  size : l.size = true
  conv : ∀ i < l.slots.length, convRow l Bs i = true
  shapes : ∀ B ∈ Bs, B.S.c = l.c ∧ B.S.ok l.perms = true
  fams : famsCheck h n₀ (Bs.map (Blk.fam l)) = true
  pos : ∀ B ∈ Bs, ∀ n : ℕ, n₀ ≤ n → (B.fam l).Pos ((n : ℝ) - n₀)

/-- A certificate for one sign, with kernels `t₀`, `t₁` that are polynomial in `s = n - n₀` and have
the common denominator `Q`. -/
structure P0Cert (m n₀ L : ℕ) (σ : ℤ) (t₀ t₁ : IntTree) (Q R D₀ D₁ : ZPoly)
    (ls₀ ls₁ : List Lev) : Prop where
  words : WordsOk t₀ t₁ L m Q R
  star₀ : StarP t₀ D₀ ls₀ n₀ 0 L
  star₁ : StarP t₁ D₁ ls₁ n₀ 1 L
  posQ : ZPoly.isPos Q = true
  posD₀ : ZPoly.isPos D₀ = true
  posD₁ : ZPoly.isPos D₁ = true
  ratio : ZPoly.eqv (ZPoly.mul R (ZPoly.ffact n₀ m))
    (ZPoly.smul σ (ZPoly.mul Q (ZPoly.pow [(n₀ : ℤ), 1] m))) = true
  levs₀ : ∀ l ∈ ls₀, ∃ Bs, LevOk 0 n₀ l Bs
  levs₁ : ∀ l ∈ ls₁, ∃ Bs, LevOk 1 n₀ l Bs

/-! ### The families of a level -/

theorem evalR_rsum (s : ℝ) (f : ℕ → ZPoly) (n : ℕ) :
    ZPoly.evalR (rsum n f) s = ∑ i ∈ range n, ZPoly.evalR (f i) s := by
  have h : ∀ l : List ℕ, ZPoly.evalR (l.foldr (fun i p => ZPoly.add (f i) p) []) s =
      (l.map fun i => ZPoly.evalR (f i) s).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons, ZPoly.evalR_add, ih, List.map_cons, List.sum_cons]
  rw [rsum, h, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

/-- The value of an entry of the table, for a list of shapes. -/
theorem evalR_cellSum (s : ℝ) (i j k : ℕ) : ∀ Bs : List Blk, ZPoly.evalR (cellSum Bs i j k) s =
    (Bs.map fun B => ZPoly.evalR B.E s * ∑ x ∈ range B.S.gens.length,
      ∑ y ∈ range B.S.gens.length, ((((B.S.W.getD x []).getD y []).getD k 0 : ℤ) : ℝ) *
        ZPoly.evalR (pentry B.M (i * B.S.gens.length + x) (j * B.S.gens.length + y)) s).sum
  | [] => rfl
  | B :: Bs => by
    have ih := evalR_cellSum s i j k Bs
    rw [cellSum] at ih
    rw [cellSum, List.foldr_cons, ZPoly.evalR_add, ZPoly.evalR_mul, ih, List.map_cons,
      List.sum_cons, Blk.cell, evalR_rsum]
    simp only [evalR_rsum, ZPoly.evalR_smul]

theorem starRHS_append (a : ℤ) (s : ℝ) (b u v : List ℕ) : ∀ Fs Gs : List Fam,
    ZPoly.evalR (starRHS a b u v (Fs ++ Gs)) s =
      ZPoly.evalR (starRHS a b u v Fs) s + ZPoly.evalR (starRHS a b u v Gs) s
  | [], Gs => by rw [List.nil_append, starRHS, evalR_nil, zero_add]
  | F :: Fs, Gs => by
    rw [List.cons_append, starRHS, starRHS, ZPoly.evalR_add, ZPoly.evalR_add,
      starRHS_append a s b u v Fs Gs, add_assoc]

/-- One level of the table agrees with its families. -/
theorem LevOk.level_eq {h n₀ : ℕ} {l : Lev} {Bs : List Blk} (H : LevOk h n₀ l Bs) (a : ℤ) (s : ℝ)
    (b u v : List ℕ) :
    ZPoly.evalR (ZPoly.mul l.F (gsum a l.c 0 (matAcc (canonFrom b u) (canonFrom b v) u v l.perms
      l.slots l.slots l.X (List.replicate (l.c + 1) [])))) s =
      ZPoly.evalR (starRHS a b u v (Bs.map (Blk.fam l))) s := by
  have hslot : ∀ f ∈ l.slots, f.1 = canonFrom b u → (pick u f.2).length = l.c := by
    intro f hf hfu
    have h1 := List.all_eq_true.mp H.slots f hf
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h1
    rw [length_pick, h1.1]
    intro p hp
    have h2 := h1.2 p hp
    rwa [Nat.blt_eq, hfu, length_canonFrom] at h2
  have e1 := (matAcc_eq a s (canonFrom b u) (canonFrom b v) u v l.perms l.slots l.slots l.X
    (List.replicate (l.c + 1) []) (by simp) hslot).2
  rw [evalR_gsum_replicate, add_zero] at e1
  -- the right-hand side as a sum over shapes
  have e2 : ∀ Cs : List Blk, (∀ B ∈ Cs, B.S.c = l.c ∧ B.S.ok l.perms = true) →
      ZPoly.evalR (starRHS a b u v (Cs.map (Blk.fam l))) s = ZPoly.evalR l.F s *
        ∑ i ∈ range l.slots.length, ∑ j ∈ range l.slots.length,
          if (l.slots.getD i ([], [])).1 = canonFrom b u ∧
              (l.slots.getD j ([], [])).1 = canonFrom b v then
            ∑ k ∈ range l.perms.length, ZPoly.evalR (cellSum Cs i j k) s *
              gval a s (pick u (l.slots.getD i ([], [])).2)
                (pick (pick v (l.slots.getD j ([], [])).2) (l.perms.getD k [])) else 0 := by
    intro Cs
    induction Cs with
    | nil =>
      intro _
      have h0 : ∀ i j k, ZPoly.evalR (cellSum [] i j k) s = 0 := fun _ _ _ => rfl
      simp only [h0, zero_mul, sum_const_zero, ite_self, mul_zero]
      rfl
    | cons B Cs ih =>
      intro hCs
      rw [List.forall_mem_cons] at hCs
      have hB : ∀ i j k, ZPoly.evalR (cellSum (B :: Cs) i j k) s =
          ZPoly.evalR B.E s * (∑ x ∈ range B.S.gens.length, ∑ y ∈ range B.S.gens.length,
            ((((B.S.W.getD x []).getD y []).getD k 0 : ℤ) : ℝ) *
              ZPoly.evalR (pentry B.M (i * B.S.gens.length + x) (j * B.S.gens.length + y)) s) +
            ZPoly.evalR (cellSum Cs i j k) s := fun i j k => by
        rw [evalR_cellSum, evalR_cellSum, List.map_cons, List.sum_cons]
      rw [List.map_cons, starRHS, ZPoly.evalR_add, ih hCs.2, ZPoly.evalR_mul]
      change ZPoly.evalR (ZPoly.mul l.F B.E) s * ZPoly.evalR (matZ a _ _ u v
        (mkFeats l.slots B.S.gens) (mkFeats l.slots B.S.gens) B.M) s + _ = _
      rw [evalR_matZ_shape hCs.1.1 hCs.1.2 H.slots, ZPoly.evalR_mul, mul_assoc, ← mul_add]
      congr 1
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun k _ => ?_
        rw [hB]
        ring
      · rw [mul_zero, add_zero]
  rw [ZPoly.evalR_mul, e1, e2 Bs H.shapes]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  by_cases hiu : (l.slots.getD i ([], [])).1 = canonFrom b u
  · rw [ite_eq_left hiu]
    refine sum_congr rfl fun j hj => ?_
    rw [slotVal]
    simp only [hiu, true_and]
    refine if_congr Iff.rfl (sum_congr rfl fun k hk => ?_) rfl
    have h1 := List.all_eq_true.mp (H.conv i (mem_range.mp hi)) j
      (List.mem_range.mpr (mem_range.mp hj))
    have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr (mem_range.mp hk))
    have h3 : ZPoly.evalR (l.x i j k) s = ZPoly.evalR (cellSum Bs i j k) s :=
      ZPoly.eqv_sound _ _ s h2
    rw [← h3, Lev.x]
  · simp only [hiu, false_and, ite_false, sum_const_zero]

/-- All levels together come from one list of families. -/
theorem exists_fams {h n₀ : ℕ} : ∀ ls : List Lev, (∀ l ∈ ls, ∃ Bs, LevOk h n₀ l Bs) →
    ∃ Fs : List Fam, famsCheck h n₀ Fs = true ∧
      (∀ F ∈ Fs, ∀ n : ℕ, n₀ ≤ n → F.Pos ((n : ℝ) - n₀)) ∧
      ∀ (a : ℤ) (s : ℝ) (b u v : List ℕ),
        ZPoly.evalR (levRHS a (canonFrom b u) (canonFrom b v) u v ls) s =
          ZPoly.evalR (starRHS a b u v Fs) s
  | [], _ => ⟨[], rfl, by simp, fun _ _ _ _ _ => rfl⟩
  | l :: ls, hls => by
    rw [List.forall_mem_cons] at hls
    obtain ⟨⟨Bs, hB⟩, hls⟩ := hls
    obtain ⟨Fs, h1, h2, h3⟩ := exists_fams ls hls
    refine ⟨Bs.map (Blk.fam l) ++ Fs, ?_, ?_, ?_⟩
    · rw [famsCheck, List.all_append, Bool.and_eq_true]
      exact ⟨hB.fams, h1⟩
    · intro F hF
      rcases List.mem_append.mp hF with hF | hF
      · obtain ⟨B, hB', rfl⟩ := List.mem_map.mp hF
        exact hB.pos B hB'
      · exact h2 F hF
    · intro a s b u v
      rw [levRHS, ZPoly.evalR_add, hB.level_eq a s b u v, h3, starRHS_append]

/-! ### The bridge -/

/-- **The frame bridge for tables.** The letters are the elements of `γ`, those of `b` are marked,
and `s = n - n₀` for the number `n` of letters. -/
theorem table_bridge {γ : Type*} [Fintype γ] [DecidableEq γ] {d n n₀ L : ℕ} {t : IntTree}
    {D : ZPoly} {ls : List Lev} {b : List γ} (hγ : Fintype.card γ = n) (hn : n₀ ≤ n)
    (hb : b.Nodup) (hstar : StarP t D ls n₀ b.length L) (hD : ZPoly.isPos D = true)
    (hls : ∀ l ∈ ls, ∃ Bs, LevOk b.length n₀ l Bs) {X : Mat d} (hX : X.PosSemidef)
    (Z : List γ → Mat d) :
    (∑ u ∈ words γ L, ∑ v ∈ words γ L,
      ZPoly.evalR (kval t b u v) ((n : ℝ) - n₀) • ((Z u)ᴴ * X * Z v)).PosSemidef := by
  obtain ⟨Fs, h1, h2, h3⟩ := exists_fams ls hls
  have hs : (0 : ℝ) ≤ (n : ℝ) - n₀ := sub_nonneg.mpr (Nat.cast_le.mpr hn)
  have hD' := ZPoly.isPos_evalR_pos _ _ hs hD
  have h := (starRHS_posSemidef (a := (n₀ : ℤ) - Int.ofNat b.length) (s := (n : ℝ) - n₀) hb (by
    rw [hγ]
    push_cast
    simp only [Int.ofNat_eq_natCast]
    push_cast
    ring) (words γ L) hX Z Fs (by rw [hγ]; exact good_of_check hn h1 h2)).smul
      (inv_nonneg.mpr hD'.le)
  convert h using 1
  simp only [smul_sum, smul_smul]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  obtain ⟨f, A, hf, hbA, huA, hvA, hbf, e⟩ :=
    starP_words hb hstar (mem_words.mp hu) (mem_words.mp hv) ((n : ℝ) - n₀)
  rw [h3, ← hbf, starRHS_map hf _ b u v hbA huA hvA] at e
  rw [← e, inv_mul_cancel_left₀ hD'.ne']

variable {m n₀ L n d : ℕ} {σ : ℤ} {t₀ t₁ : IntTree} {Q R D₀ D₁ : ZPoly} {ls₀ ls₁ : List Lev}

/-- A certificate gives the operator inequality on the slice `∑ i, A i ≤ n`. -/
theorem P0Cert.posSemidef (C : P0Cert m n₀ L σ t₀ t₁ Q R D₀ D₁ ls₀ ls₁) (hm : 0 < m)
    (hmL : m ≤ 2 * L + 1) (hmn : m ≤ n₀) (hn : n₀ ≤ n) {A : Fin n → Mat d}
    (hA : ∀ i, (A i).PosSemidef) (h1 : ((n : ℝ) • (1 : Mat d) - ∑ i, A i).PosSemidef) :
    (1 + (σ : ℝ) • distinctMean m A).PosSemidef := by
  have hs : (0 : ℝ) ≤ (n : ℝ) - n₀ := sub_nonneg.mpr (Nat.cast_le.mpr hn)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (hm.trans_le (hmn.trans hn))
  have hi : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn0.le
  set B : Fin n → Mat d := fun i => (n : ℝ)⁻¹ • A i with hB
  have hBp : ∀ i, (B i).PosSemidef := fun i => (hA i).smul hi
  have hB1 : (1 - ∑ i, B i).PosSemidef := by
    have h2 := h1.smul hi
    rwa [smul_sub, smul_smul, inv_mul_cancel₀ hn0.ne', one_smul, smul_sum] at h2
  have hQ := ZPoly.isPos_evalR_pos _ _ hs C.posQ
  have e0 := table_bridge (b := []) (Fintype.card_fin n) hn List.nodup_nil C.star₀ C.posD₀ C.levs₀
    hB1 (wordOp B)
  have e1 := Matrix.posSemidef_sum univ fun k _ =>
    table_bridge (b := [k]) (Fintype.card_fin n) hn (List.nodup_singleton k) C.star₁ C.posD₁
      C.levs₁ (hBp k) (wordOp B)
  have e2 := (e0.add e1).smul (inv_nonneg.mpr hQ.le)
  rw [word_identity C.words hm hmL (fun i => (hBp i).isHermitian) _] at e2
  have hr := ZPoly.eqv_sound _ _ ((n : ℝ) - n₀) C.ratio
  have hx : ZPoly.evalR [(n₀ : ℤ), 1] ((n : ℝ) - n₀) = n := by
    simp only [ZPoly.evalIn_cons, ZPoly.evalIn_nil]
    push_cast
    ring
  change ZPoly.evalR _ _ = ZPoly.evalR _ _ at hr
  rw [ZPoly.evalR_mul, ZPoly.evalR_smul, ZPoly.evalR_mul, ZPoly.evalR_pow, hx,
    ZPoly.evalR_ffact_natCast n _ m n₀ (by push_cast; ring)] at hr
  have hf : (n.descFactorial m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (hmn.trans hn)).ne'
  have hS : distinctSum m B = ((n : ℝ)⁻¹ ^ m * n.descFactorial m) • distinctMean m A := by
    have h2 := distinctMean_smul (n : ℝ)⁻¹ m A
    rw [mul_smul, smul_comm, ← h2, distinctMean, smul_smul, mul_inv_cancel₀ hf, one_smul]
  convert e2 using 1
  rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hQ.ne', one_smul, hS, smul_smul]
  congr 2
  rw [inv_pow]
  field_simp
  linarith

end AutoMath.RechtReP0Core
