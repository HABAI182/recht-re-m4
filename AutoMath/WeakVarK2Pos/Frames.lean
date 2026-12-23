module

public import AutoMath.RechtReL7Core.L7Bridge

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Families with few letters, and matrices in Bernstein form

The frame bridge of `RechtReL7Core` needs `h + 2 c ≤ n` for `h` marked letters and frames of `c`
pairs. For `c = 1` the families also define positive kernels if `n ≤ h + 1`, because all their
values are zero. The second part gives positive forms for matrices
`N s i j = s ^ (w i + w j) * ∑ r, b r s * B r i j` with nonnegative `b r s` and integer matrices
`B r` that pass the test of diagonal dominance.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

/-! ### Families with frames of one pair on at most one unmarked letter -/

section Small

variable {b : List γ} {a : ℤ} {s : ℝ}

theorem evalR_gramZ_small (hb : b.Nodup) (hs : s + a + b.length = Fintype.card γ)
    (hc : Fintype.card γ ≤ b.length + 1) {X Y : List γ} (hX : X.length = 1) (hY : Y.length = 1)
    (hXb : ∀ x ∈ X, x ∉ b) (hYb : ∀ y ∈ Y, y ∉ b) : ZPoly.evalR (gramZ a X Y) s = 0 := by
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hX
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hY
  have hx : x ∉ b := hXb x (by simp)
  have hy : y ∉ b := hYb y (by simp)
  have hcard : ∀ l : List γ, l.Nodup → l.length ≤ Fintype.card γ := fun l hl => by
    rw [← List.toFinset_card_of_nodup hl]
    exact card_le_univ _
  have h1 := hcard (x :: b) (List.nodup_cons.mpr ⟨hx, hb⟩)
  rw [List.length_cons] at h1
  have hxy : x = y := by
    by_contra hne
    have h2 := hcard (x :: y :: b)
      (List.nodup_cons.mpr ⟨by simp [hne, hx], List.nodup_cons.mpr ⟨hy, hb⟩⟩)
    simp only [List.length_cons] at h2
    omega
  subst hxy
  have h2 : s + a = 1 := by
    have h3 : (Fintype.card γ : ℝ) = b.length + 1 := by exact_mod_cast le_antisymm hc h1
    linarith
  have e : gramZ a [x] [x] = ZPoly.smul (Int.mul (sgn 0) (Int.ofNat (Nat.pow 2 1)))
      (ZPoly.ffact (a - Int.ofNat (1 + 0)) (1 - 0)) := by simp [gramZ, gramQ]
  rw [e, ZPoly.evalR_smul, ZPoly.evalR_ffact_natCast 0]
  · simp
  · simp only [Int.ofNat_eq_natCast]
    push_cast
    linarith

theorem evalR_termZ_small (hb : b.Nodup) (hs : s + a + b.length = Fintype.card γ)
    (hc : Fintype.card γ ≤ b.length + 1) {X : List γ} (hX : X.length = 1)
    (hXb : ∀ x ∈ X, x ∉ b) (v : List γ) : ∀ ts, TermsOk b 1 v ts →
    ZPoly.evalR (termZ a X v ts) s = 0
  | [], _ => by simp [termZ]
  | t :: ts, h => by
    obtain ⟨h1, -, h3⟩ := h t List.mem_cons_self
    rw [termZ, ZPoly.evalR_add, ZPoly.evalR_smul, evalR_gramZ_small hb hs hc hX h1 hXb h3,
      evalR_termZ_small hb hs hc hX hXb v ts fun t ht => h t (List.mem_cons_of_mem _ ht)]
    simp

theorem evalR_termsZ_small (hb : b.Nodup) (hs : s + a + b.length = Fintype.card γ)
    (hc : Fintype.card γ ≤ b.length + 1) (u v : List γ) {tb : List (ℤ × List ℕ)}
    (hv : TermsOk b 1 v tb) : ∀ ts, TermsOk b 1 u ts → ZPoly.evalR (termsZ a u v tb ts) s = 0
  | [], _ => by simp [termsZ]
  | t :: ts, h => by
    obtain ⟨h1, -, h3⟩ := h t List.mem_cons_self
    rw [termsZ, ZPoly.evalR_add, ZPoly.evalR_smul, evalR_termZ_small hb hs hc h1 h3 v tb hv,
      evalR_termsZ_small hb hs hc u v hv ts fun t ht => h t (List.mem_cons_of_mem _ ht)]
    simp

theorem evalR_matZ_small (hb : b.Nodup) (hs : s + a + b.length = Fintype.card γ)
    (hc : Fintype.card γ ≤ b.length + 1) {F : Fam} (hF : F.wf b.length = true) (hc1 : F.c = 1)
    (u v : List γ) :
    ZPoly.evalR (matZ a (canonFrom b u) (canonFrom b v) u v F.feats F.feats F.M) s = 0 := by
  have hwf : ∀ i : Fin F.feats.length, F.feats[i].wf b.length 1 = true := fun i =>
    hc1 ▸ List.all_eq_true.mp hF _ (List.getElem_mem i.2)
  rw [evalR_matZ]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have h : ZPoly.evalR (Egram a b u v F.feats[i] F.feats[j]) s = 0 := by
    rw [Egram]
    split_ifs with h
    · exact evalR_termsZ_small hb hs hc u v (Feat.wf_sound (hwf j) h.2) _
        (Feat.wf_sound (hwf i) h.1)
    · rfl
  exact mul_eq_zero_of_right _ h

end Small

/-- What is required of a family. In contrast to `Fam.Good` the number of letters may be small. -/
structure Good (F : Fam) (h n : ℕ) (s : ℝ) : Prop where
  wf : F.wf h = true
  card : h + 2 * F.c ≤ n ∨ F.c = 1 ∧ n ≤ h + 1
  scalar : 0 ≤ ZPoly.evalR F.E s
  pos : F.Pos s

/-- **The frame bridge**, for all numbers of letters allowed in `Good`. -/
theorem star_psd {d : ℕ} {a : ℤ} {b : List γ} {s : ℝ} (hb : b.Nodup)
    (hs : s + a + b.length = Fintype.card γ) (W : Finset (List γ)) {X : Mat d} (hX : X.PosSemidef)
    (Z : List γ → Mat d) : ∀ Fs : List Fam, (∀ F ∈ Fs, Good F b.length (Fintype.card γ) s) →
    (∑ u ∈ W, ∑ v ∈ W, ZPoly.evalR (starRHS a b u v Fs) s • ((Z u)ᴴ * X * Z v)).PosSemidef
  | [], _ => by simpa [starRHS] using Matrix.PosSemidef.zero
  | F :: Fs, h => by
    have ih := star_psd hb hs W hX Z Fs fun F hF => h F (List.mem_cons_of_mem _ hF)
    obtain ⟨hwf, hc, hE, hpos⟩ := h F List.mem_cons_self
    simp only [starRHS, ZPoly.evalR_add, add_smul, sum_add_distrib]
    refine Matrix.PosSemidef.add ?_ ih
    rcases hc with hc | ⟨hc1, hc⟩
    · have h1 := starRHS_posSemidef hb hs W hX Z [F] fun G hG => by
        rw [List.mem_singleton.mp hG]
        exact ⟨hwf, hc, hE, hpos⟩
      simpa only [starRHS, ZPoly.evalR_add, ZPoly.evalIn_nil, add_zero] using h1
    · simp only [ZPoly.evalR_mul, evalR_matZ_small hb hs hc hwf hc1, mul_zero, zero_smul,
        sum_const_zero]
      exact Matrix.PosSemidef.zero

/-! ### Marked letters outside a word -/

/-- All patterns of the families contain the label `i`. -/
def marksIn (i : ℕ) (Fs : List Fam) : Bool :=
  Fs.all fun F => F.feats.all fun f => f.pat.elem i

omit [Fintype γ] in
/-- If all patterns contain the label of a marked letter, the kernel vanishes at the words without
this letter. -/
theorem starRHS_zero {a : ℤ} {b u : List γ} {x : γ} (hx : x ∈ b) (hxu : x ∉ u) (v : List γ)
    (s : ℝ) : ∀ Fs : List Fam, marksIn (b.idxOf x) Fs = true →
    ZPoly.evalR (starRHS a b u v Fs) s = 0
  | [], _ => by simp [starRHS]
  | F :: Fs, h => by
    rw [marksIn, List.all_cons, Bool.and_eq_true] at h
    rw [starRHS, ZPoly.evalR_add, ZPoly.evalR_mul, evalR_matZ,
      starRHS_zero hx hxu v s Fs h.2, add_zero]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_)
    rw [Egram, ite_eq_right]
    · exact mul_zero _
    rintro ⟨h1, -⟩
    have h2 := List.all_eq_true.mp h.1 _ (List.getElem_mem i.2)
    rw [List.elem_eq_mem, decide_eq_true_eq] at h2
    change _ ∈ F.feats[i].pat at h2
    rw [← h1, canonFrom_eq_map, List.mem_map] at h2
    obtain ⟨y, hy, hyx⟩ := h2
    rw [← idxOf_eq_of_prefix (prefix_seen u b) hx] at hyx
    exact hxu ((List.idxOf_inj (mem_seen_of_mem u b hy)).mp hyx ▸ hy)

/-! ### Bernstein form -/

theorem posForm_zero (k : ℕ) : PosForm k fun _ _ => 0 := fun d X _ Z => by
  simpa using Matrix.PosSemidef.zero

theorem posForm_add {k : ℕ} {e f : ℕ → ℕ → ℝ} (he : PosForm k e) (hf : PosForm k f) :
    PosForm k fun i j => e i j + f i j := fun d X hX Z => by
  simpa only [add_smul, sum_add_distrib] using (he d X hX Z).add (hf d X hX Z)

theorem posForm_smul {k : ℕ} {e : ℕ → ℕ → ℝ} (he : PosForm k e) {r : ℝ} (hr : 0 ≤ r) :
    PosForm k fun i j => r * e i j := fun d X hX Z => by
  simpa only [mul_smul, smul_sum] using (he d X hX Z).smul hr

/-- Congruence with a diagonal matrix. -/
theorem posForm_diag {k : ℕ} {e : ℕ → ℕ → ℝ} (he : PosForm k e) (w : ℕ → ℝ) :
    PosForm k fun i j => w i * w j * e i j := fun d X hX Z => by
  have h := he d X hX fun i => w i • Z i
  convert h using 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_smul, star_trivial, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, smul_smul]
  congr 1
  ring

/-- The combination `∑ r, b r * B r i j`. -/
def lin (i j : ℕ) : List ZPoly → List IMat → ZPoly
  | b :: bs, B :: Bs => ZPoly.add (ZPoly.smul (entry B i j) b) (lin i j bs Bs)
  | _, _ => []

/-- All matrices pass the test of diagonal dominance. -/
def sddAll (k : ℕ) : List IMat → List IMat → Bool
  | B :: Bs, T :: Ts => checkSDD k B T && sddAll k Bs Ts
  | [], [] => true
  | _, _ => false

theorem posForm_lin {k : ℕ} {s : ℝ} : ∀ (bs : List ZPoly) (Bs Ts : List IMat),
    (∀ b ∈ bs, 0 ≤ ZPoly.evalR b s) → sddAll k Bs Ts = true →
    PosForm k fun i j => ZPoly.evalR (lin i j bs Bs) s
  | [], _, _, _, _ => by simpa [lin] using posForm_zero k
  | _ :: _, [], _, _, _ => by simpa [lin] using posForm_zero k
  | _ :: _, _ :: _, [], _, h => by simp [sddAll] at h
  | b :: bs, B :: Bs, T :: Ts, hb, h => by
    rw [sddAll, Bool.and_eq_true] at h
    have h1 : PosForm k fun i j => (entry B i j : ℝ) := fun d X hX Z => checkSDD_sound h.1 hX Z
    have h2 := posForm_add (posForm_smul h1 (hb b List.mem_cons_self))
      (posForm_lin bs Bs Ts (fun p hp => hb p (List.mem_cons_of_mem _ hp)) h.2)
    simpa only [lin, ZPoly.evalR_add, ZPoly.evalR_smul, mul_comm] using h2

/-- The monomial `s ^ k`. -/
def mono : ℕ → ZPoly
  | 0 => [1]
  | k + 1 => 0 :: mono k

theorem evalR_mono (s : ℝ) : ∀ k, ZPoly.evalR (mono k) s = s ^ k
  | 0 => by simp [mono]
  | k + 1 => by rw [mono, ZPoly.evalR_cons, evalR_mono s k, pow_succ']; simp

/-- The matrix `N` is the matrix in Bernstein form with weights `w`. -/
def bernCheck (k : ℕ) (N : PMat) (w : List ℕ) (bs : List ZPoly) (Bs : List IMat) : Bool :=
  (List.range k).all fun i => (List.range k).all fun j =>
    ZPoly.eqv (pentry N i j) (ZPoly.mul (mono (w.getD i 0 + w.getD j 0)) (lin i j bs Bs))

theorem posForm_of_bern {k : ℕ} {N : PMat} {w : List ℕ} {bs : List ZPoly} {Bs Ts : List IMat}
    {s : ℝ} (hN : bernCheck k N w bs Bs = true) (hT : sddAll k Bs Ts = true)
    (hb : ∀ b ∈ bs, 0 ≤ ZPoly.evalR b s) : PosForm k (pval N s) := by
  have h := posForm_diag (posForm_lin bs Bs Ts hb hT) fun i => s ^ w.getD i 0
  intro d X hX Z
  convert h d X hX Z using 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hN i (List.mem_range.mpr i.2)) j
    (List.mem_range.mpr j.2)
  have h2 := ZPoly.eqv_sound _ _ s h1
  congr 1
  rw [pval]
  refine h2.trans ?_
  rw [← ZPoly.evalR, ZPoly.evalR_mul, evalR_mono, pow_add]

end AutoMath.WeakVarK2Pos
