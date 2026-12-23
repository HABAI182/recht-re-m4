module

public import AutoMath.WeakVarK2Pos.Identity

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Soundness of the finite checks

The checks of a certificate that the kernel evaluates give the hypotheses of `Valid`.
-/

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

variable {chk : List ℕ → Bool}

theorem walk_sound : ∀ {L k : ℕ} {w : List ℕ}, walk chk L k w = true →
    ∀ q ∈ rgsFrom L k, chk (w ++ q) = true
  | 0, _, w, h, q, hq => by
    rw [rgsFrom, List.mem_singleton] at hq
    rwa [hq, List.append_nil]
  | L + 1, k, w, h, q, hq => by
    rw [walk, List.all_eq_true] at h
    rw [rgsFrom, List.mem_flatMap] at hq
    obtain ⟨x, hx, hq⟩ := hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    simpa using walk_sound (h x hx) r hr

/-- One step of the check. -/
theorem walk_succ {L k : ℕ} {w : List ℕ}
    (h : ∀ x < k + 1, walk chk L (if x < k then k else k + 1) (w ++ [x]) = true) :
    walk chk (L + 1) k w = true := by
  rw [walk, List.all_eq_true]
  exact fun x hx => h x (List.mem_range.mp hx)

theorem coef_of_poly {C : Cert} {M : ℕ} (h : ∀ l ≤ M, walk (chkPoly C) l 0 [] = true) (s : ℝ) :
    ∀ l ≤ M, ∀ w ∈ allRGS l, ZPoly.evalR (coefZ C w) s = ZPoly.evalR (targetZ C w) s :=
  fun l hl w hw => ZPoly.eqv_sound _ _ s (walk_sound (h l hl) w hw)

theorem evalR_zero (p : ZPoly) : ZPoly.evalR p 0 = (p.headD 0 : ℤ) := by
  cases p <;> simp

theorem coef_of_point {C : Cert} {M : ℕ} (h : ∀ l ≤ M, walk (chkPoint C) l 0 [] = true) :
    ∀ l ≤ M, ∀ w ∈ allRGS l, ZPoly.evalR (coefZ C w) 0 = ZPoly.evalR (targetZ C w) 0 := by
  intro l hl w hw
  have h1 := walk_sound (h l hl) w hw
  rw [List.nil_append, chkPoint, beq_iff_eq] at h1
  rw [evalR_zero, evalR_zero, h1]

/-- The checks for a family, apart from the positivity of its matrix. The numbers of letters start
at `m`, where `s = a`. -/
theorem good_of_check {F : Fam} {h m n : ℕ} {s : ℝ} (a : ℤ) (hw : F.wf h = true)
    (hc : (Nat.ble (h + 2 * F.c) m || Nat.beq F.c 1) = true) (hm : m ≤ n)
    (hE : ZPoly.allNonneg (ZPoly.shift a F.E) = true) (hs : 0 ≤ s - a) (hp : F.Pos s) :
    Good F h n s := by
  refine ⟨hw, ?_, ?_, hp⟩
  · rw [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact Or.inl ((Nat.le_of_ble_eq_true hc).trans hm)
    · have h1 := Nat.eq_of_beq_eq_true hc
      omega
  · have h1 := ZPoly.allNonneg_evalR_nonneg _ _ hs hE
    rwa [ZPoly.evalR_shift, sub_add_cancel] at h1

/-- The weight `(b - s) ^ i * (s - a) ^ j`. -/
def bern (a b : ℤ) (i j : ℕ) : ZPoly := ZPoly.mul (ZPoly.pow [b, -1] i) (ZPoly.pow [-a, 1] j)

theorem evalR_powZ (p : ZPoly) (x : ℝ) : ∀ k, ZPoly.evalR (ZPoly.pow p k) x = ZPoly.evalR p x ^ k
  | 0 => by simp [ZPoly.pow]
  | k + 1 => by rw [ZPoly.pow, ZPoly.evalR_mul, evalR_powZ p x k, pow_succ']

theorem evalR_bern_nonneg {a b : ℤ} {s : ℝ} (ha : (a : ℝ) ≤ s) (hb : s ≤ b) (i j : ℕ) :
    0 ≤ ZPoly.evalR (bern a b i j) s := by
  rw [bern, ZPoly.evalR_mul, evalR_powZ, evalR_powZ]
  refine mul_nonneg (pow_nonneg ?_ i) (pow_nonneg ?_ j)
  · simp only [ZPoly.evalIn_cons, ZPoly.evalIn_nil]
    push_cast
    linarith
  · simp only [ZPoly.evalIn_cons, ZPoly.evalIn_nil]
    push_cast
    linarith

end AutoMath.WeakVarK2Pos
