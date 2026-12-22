module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import AutoMath.RechtRe7.Bounds

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Failure of the lower bound for seven, eight, nine and ten matrices

For `n = 7, 8, 9, 10` the example consists of `n` real `n × n` matrices whose average is `1`. The
matrix with index `j` has only four different entries, which depend on whether the row and the
column are equal to `j` and to each other. A simultaneous permutation of rows and columns therefore
permutes the `n` matrices, and the sum of all entries of a word is the same for all septuples of
distinct indices. One word determines the quadratic form of the average at the all-ones vector `u`.
Divided by `n = ⟨u, u⟩` its values are

* `-23323/15625` for `n = 7`,
* `-2092327/1771561` for `n = 8`,
* `-283320747/244140625` for `n = 9`,
* `-271956717/262609375` for `n = 10`.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace AutoMath.RechtRe7

open RechtReL7Core (Mat)

/-- The integer matrix with index `j`: the diagonal entry is `p` at `j` and `q` elsewhere, the other
entries are `r` in the row and in the column `j` and `s` elsewhere. -/
def M (n : ℕ) (p q r s : ℤ) (j : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun a b =>
    if a = b then if a = j then p else q else if a = j ∨ b = j then r else s

/-- The matrices of the example. -/
noncomputable def B (n : ℕ) (p q r s c : ℤ) (j : Fin n) : Mat n :=
  (c : ℝ)⁻¹ • (Int.castRingHom ℂ).mapMatrix (M n p q r s j)

section Family

variable {n : ℕ} {p q r s c : ℤ}

theorem M_perm (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (M n p q r s (σ j)).submatrix σ σ = M n p q r s j := by
  ext a b
  simp only [M, Matrix.submatrix_apply, Matrix.of_apply, σ.injective.eq_iff]

/-! ### Positivity -/

theorem M_apply_real (j a b : Fin n) : ((M n p q r s j a b : ℤ) : ℝ) =
    (if a = b then (q - s : ℝ) else 0) + s + (if a = j then (r - s : ℝ) else 0) +
      (if b = j then (r - s : ℝ) else 0) +
        if a = j then if b = j then (p - q - 2 * r + 2 * s : ℝ) else 0 else 0 := by
  rcases eq_or_ne j a with rfl | ha <;> rcases eq_or_ne j b with rfl | hb
  · simp [M]
    ring
  · simp [M, hb, hb.symm]
  · simp [M, ha.symm]
  · by_cases hab : a = b <;> simp [M, ha.symm, hb.symm, hab]

theorem M_form (j : Fin n) (x : Fin n → ℝ) :
    star x ⬝ᵥ ((Int.castRingHom ℝ).mapMatrix (M n p q r s j)).mulVec x =
      (q - s) * ∑ a, x a ^ 2 + s * (∑ a, x a) ^ 2 + 2 * (r - s) * x j * ∑ a, x a +
        (p - q - 2 * r + 2 * s) * x j ^ 2 := by
  have e : star x ⬝ᵥ ((Int.castRingHom ℝ).mapMatrix (M n p q r s j)).mulVec x =
      ∑ a, ∑ b, x a * (((M n p q r s j a b : ℤ) : ℝ) * x b) := by
    simp [dotProduct, Matrix.mulVec, mul_sum]
  rw [e]
  simp only [M_apply_real, add_mul, mul_add, sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
    sum_ite_eq, sum_ite_eq', sum_ite_irrel, sum_const_zero, mem_univ, ite_true, ← mul_sum,
    ← sum_mul]
  have e1 : ∑ a, x a * ((q - s : ℝ) * x a) = (q - s) * ∑ a, x a ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by ring
  simp only [sub_mul, mul_sub, sum_sub_distrib] at e1 ⊢
  rw [← sub_eq_zero] at e1 ⊢
  rw [← e1]
  ring

theorem M_posSemidef (hp : 0 < p) (hs : s ≤ q) (hn : 1 < n)
    (h : (n - 1) * r ^ 2 ≤ p * (q - s + (n - 1) * s)) (j : Fin n) :
    ((Int.castRingHom ℝ).mapMatrix (M n p q r s j)).PosSemidef := by
  have ht : (M n p q r s j)ᵀ = M n p q r s j := by
    ext a b
    simp only [M, Matrix.transpose_apply, Matrix.of_apply, eq_comm (a := b)]
    split_ifs <;> simp_all
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (congrArg (Int.castRingHom ℝ).mapMatrix ht) fun x => ?_
  rw [M_form, ← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j)]
  have hc := sq_sum_le_card_mul_sum_sq (s := univ.erase j) (f := x)
  rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, Nat.cast_sub hn.le,
    Nat.cast_one] at hc
  set t := ∑ a ∈ univ.erase j, x a
  set u := ∑ a ∈ univ.erase j, x a ^ 2
  have hN : (0 : ℝ) < n - 1 := by
    rw [sub_pos]
    exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hs' : (0 : ℝ) ≤ q - s := by
    rw [sub_nonneg]
    exact_mod_cast hs
  have h' : ((n : ℝ) - 1) * r ^ 2 ≤ p * (q - s + (n - 1) * s) := by exact_mod_cast h
  refine nonneg_of_mul_nonneg_right (a := p * (n - 1 : ℝ)) ?_ (mul_pos hp' hN)
  have h1 := mul_le_mul_of_nonneg_left hc (mul_nonneg hp'.le hs')
  have h2 := mul_le_mul_of_nonneg_right h' (sq_nonneg t)
  have h3 := mul_nonneg hN.le (sq_nonneg (p * x j + r * t))
  linarith

open scoped MatrixOrder in
theorem B_posSemidef (hc : 0 < c) (hp : 0 < p) (hs : s ≤ q) (hn : 1 < n)
    (h : (n - 1) * r ^ 2 ≤ p * (q - s + (n - 1) * s)) (j : Fin n) :
    (B n p q r s c j).PosSemidef := by
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (M_posSemidef hp hs hn h j).nonneg
  have e : (Int.castRingHom ℂ).mapMatrix (M n p q r s j) =
      (Complex.ofRealHom.mapMatrix X)ᴴ * Complex.ofRealHom.mapMatrix X := by
    have e1 : (Complex.ofRealHom.mapMatrix X)ᴴ = Complex.ofRealHom.mapMatrix (star X) := by
      ext a b
      simp [Matrix.star_eq_conjTranspose]
    rw [e1, ← map_mul, ← hX]
    ext a b
    simp
  rw [B, e]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul
    (inv_nonneg.mpr (Int.cast_nonneg hc.le))

/-! ### The average and the words -/

theorem avgAll_B (hc : 0 < c) (hn : 0 < n)
    (h : ∑ j, M n p q r s j = Matrix.diagonal fun _ => (n * c : ℤ)) :
    avgAll n n (B n p q r s c) = 1 := by
  have hc' : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [avgAll, B, ← smul_sum, ← map_sum, h, smul_smul]
  ext a b
  by_cases hab : a = b
  · subst hab
    simp [Matrix.diagonal]
    field_simp
  · simp [Matrix.diagonal, hab]

/-- The integer word of a septuple. -/
def wordM (n : ℕ) (p q r s : ℤ) (t : Fin 7 → Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  M n p q r s (t 0) * M n p q r s (t 1) * M n p q r s (t 2) * M n p q r s (t 3) *
    M n p q r s (t 4) * M n p q r s (t 5) * M n p q r s (t 6)

/-- The word with the indices `0, 1, …, 6`, applied step by step to the all-ones vector. -/
theorem sum_wordM_castLE (hn : 7 ≤ n) (x : Fin 8 → Fin n → ℤ) (hx : x 7 = fun _ => 1)
    (h : ∀ i : Fin 7, (M n p q r s (Fin.castLE hn i)).mulVec (x i.succ) = x i.castSucc) :
    ∑ a, ∑ b, wordM n p q r s (Fin.castLE hn) a b = ∑ a, x 0 a := by
  have e : ∀ X : Matrix (Fin n) (Fin n) ℤ, ∑ a, ∑ b, X a b = ∑ a, X.mulVec (x 7) a :=
    fun X => by simp [hx, Matrix.mulVec, dotProduct]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  simp only [Fin.reduceSucc, Fin.reduceCastSucc] at h0 h1 h2 h3 h4 h5 h6
  rw [e, wordM]
  simp only [← Matrix.mulVec_mulVec, h6, h5, h4, h3, h2, h1, h0]

/-- The sum of all entries is the same for all words with pairwise distinct letters. -/
theorem sum_wordM (hn : 7 ≤ n) {t : Fin 7 → Fin n} (ht : Function.Injective t) :
    ∑ a, ∑ b, wordM n p q r s t a b = ∑ a, ∑ b, wordM n p q r s (Fin.castLE hn) a b := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin 7, σ (Fin.castLE hn i) = t i := by
    have := Equiv.Perm.isMultiplyPretransitive (Fin n) 7
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin n)) (Fin.castLEEmb hn)
      (⟨t, ht⟩ : Fin 7 ↪ Fin n)
    exact ⟨σ, fun i => DFunLike.congr_fun hσ i⟩
  have h : (wordM n p q r s t).submatrix σ σ = wordM n p q r s (Fin.castLE hn) := by
    simp only [wordM, ← hσ, ← Matrix.submatrix_mul_equiv _ _ _ σ, M_perm]
  rw [← h, ← Equiv.sum_comp σ]
  exact sum_congr rfl fun a _ => (Equiv.sum_comp σ _).symm

theorem quad_avgDistinct7_B (hn : 7 ≤ n) {w : ℤ}
    (h : ∑ a, ∑ b, wordM n p q r s (Fin.castLE hn) a b = w) :
    ∑ a, ∑ b, avgDistinct7 n n (B n p q r s c) a b = (((c : ℝ)⁻¹ ^ 7 * w : ℝ) : ℂ) := by
  have e : ∀ t : Fin 7 → Fin n, (List.ofFn fun i => B n p q r s c (t i)).prod =
      ((c : ℝ)⁻¹ ^ 7) • (Int.castRingHom ℂ).mapMatrix (wordM n p q r s t) := by
    intro t
    rw [prod_seven]
    simp only [B, wordM, map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  have h1 : ∀ t : Fin 7 → Fin n, Function.Injective t →
      ∑ a, ∑ b, (List.ofFn fun i => B n p q r s c (t i)).prod a b =
        ((c : ℝ)⁻¹ ^ 7) • ((w : ℤ) : ℂ) := by
    intro t ht
    simp only [e, Matrix.smul_apply, ← smul_sum, ← h, ← sum_wordM hn ht, Int.cast_sum]
    rfl
  have h2 : ∑ a, ∑ b, avgDistinct7 n n (B n p q r s c) a b = (n.descFactorial 7 : ℝ)⁻¹ •
      ∑ t : Fin 7 → Fin n with Function.Injective t,
        ∑ a, ∑ b, (List.ofFn fun i => B n p q r s c (t i)).prod a b := by
    simp only [avgDistinct7, Matrix.smul_apply, Matrix.sum_apply, ← smul_sum]
    refine congrArg _ (Eq.symm ?_)
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  have h3 : (n.descFactorial 7 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hn).ne'
  rw [h2, sum_congr rfl fun t ht => h1 t (mem_filter.mp ht).2, sum_const, card_injective,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ h3, Complex.real_smul]
  push_cast
  rfl

/-- The lower bound fails in every dimension `d ≥ n` if one word has a sufficiently negative sum of
entries. -/
theorem not_lower_of_chain (hn : 7 ≤ n) (hc : 0 < c) (hp : 0 < p) (hs : s ≤ q)
    (h : (n - 1) * r ^ 2 ≤ p * (q - s + (n - 1) * s))
    (hsum : ∑ j, M n p q r s j = Matrix.diagonal fun _ => (n * c : ℤ))
    (x : Fin 8 → Fin n → ℤ) (hx : x 7 = fun _ => 1)
    (hstep : ∀ i : Fin 7, (M n p q r s (Fin.castLE hn i)).mulVec (x i.succ) = x i.castSucc)
    (hw : ∑ a, x 0 a + n * c ^ 7 < 0) {d : ℕ} (hd : n ≤ d) : ¬ RechtRe7LowerHolds n d := by
  intro H
  have h1 := lower_mono (by omega) hd H (B n p q r s c) (B_posSemidef hc hp hs (by omega) h)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [avgAll_B hc (by omega) hsum, CStarRing.norm_one, one_pow, one_smul] at h1
  have h0 := h1.dotProduct_mulVec_nonneg (fun _ => 1)
  have e : star (fun _ : Fin n => (1 : ℂ)) ⬝ᵥ
      (1 + avgDistinct7 n n (B n p q r s c)).mulVec (fun _ => 1) =
        n + ∑ a, ∑ b, avgDistinct7 n n (B n p q r s c) a b := by
    simp [dotProduct, Matrix.mulVec, sum_add_distrib, Matrix.one_apply]
  rw [e, quad_avgDistinct7_B hn (sum_wordM_castLE hn x hx hstep), ← Complex.ofReal_natCast,
    ← Complex.ofReal_add, Complex.zero_le_real] at h0
  have hc' : (0 : ℝ) < c := Int.cast_pos.mpr hc
  have h2 := mul_nonneg (pow_nonneg hc'.le 7) h0
  rw [mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc'.ne', one_pow, one_mul] at h2
  have h3 : ((∑ a, x 0 a : ℤ) : ℝ) + n * c ^ 7 < 0 := by exact_mod_cast hw
  linarith

end Family

/-! ### The four examples -/

/-- The word applied step by step to the all-ones vector, last vector first, for `n = 7`. -/
def chain_seven : Fin 8 → Fin 7 → ℤ :=
  ![
    ![-329567908369, -230828396841, -133979740041, -52119565841, 5528444159, 34352449159,
      34352449159],
    ![-4047007951, -6476459801, -3709355321, -1370493201, 276592799, 1100135799, 1100135799],
    ![-96757899, -96757899, -87110681, -20286049, 26773551, 50303351, 50303351],
    ![-1918399, -1918399, -1918399, 266511, 1611071, 2283351, 2283351],
    ![-26411, -26411, -26411, -26411, 74431, 93639, 93639],
    ![49, 49, 49, 49, 49, 3479, 3479],
    ![21, 21, 21, 21, 21, 21, 119],
    ![1, 1, 1, 1, 1, 1, 1]]

/-- The lower bound fails for `n = 7` in every dimension `d ≥ 7`. -/
theorem not_lower_seven {d : ℕ} (hd : 7 ≤ d) : ¬ RechtRe7LowerHolds 7 d :=
  not_lower_of_chain (p := 59) (q := 31) (r := 10) (s := -4) (c := 35)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) chain_seven (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hd

/-- The word applied step by step to the all-ones vector, last vector first, for `n = 8`. -/
def chain_eight : Fin 8 → Fin 8 → ℤ :=
  ![
    ![-83424585, -55724873, -29705033, -8207689, 6784695, 14280887, 14280887, -42409065],
    ![-3510863, -4721391, -2355951, -401647, 961297, 1642769, 1642769, -3510863],
    ![-254233, -254233, -149241, 28423, 152327, 214279, 214279, -254233],
    ![-15199, -15199, -15199, 10497, 21761, 27393, 27393, -15199],
    ![-585, -585, -585, -585, 2775, 3287, 3287, -585],
    ![17, 17, 17, 17, 17, 369, 369, 17],
    ![7, 7, 7, 7, 7, 7, 39, 7],
    ![1, 1, 1, 1, 1, 1, 1, 1]]

/-- The lower bound fails for `n = 8` in every dimension `d ≥ 8`. -/
theorem not_lower_eight {d : ℕ} (hd : 8 ≤ d) : ¬ RechtRe7LowerHolds 8 d :=
  not_lower_of_chain (p := 18) (q := 10) (r := 3) (s := -1) (c := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) chain_eight (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hd

/-- The word applied step by step to the all-ones vector, last vector first, for `n = 9`. -/
def chain_nine : Fin 8 → Fin 9 → ℤ :=
  ![
    ![-29748678435, -19961569125, -10169407845, -1809119205, 4103129115, 7059253275, 7059253275,
      -10140014565, -10140014565],
    ![-414214155, -823445595, -415438875, -67093515, 179250165, 302422005, 302422005, -414214155,
      -414214155],
    ![-14432985, -14432985, -14484015, 30375, 10294695, 15426855, 15426855, -14432985, -14432985],
    ![-412695, -412695, -412695, 189945, 617625, 831465, 831465, -412695, -412695],
    ![-7965, -7965, -7965, -7965, 34965, 43875, 43875, -7965, -7965],
    ![45, 45, 45, 45, 45, 2205, 2205, 45, 45],
    ![15, 15, 15, 15, 15, 15, 105, 15, 15],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- The lower bound fails for `n = 9` in every dimension `d ≥ 9`. -/
theorem not_lower_nine {d : ℕ} (hd : 9 ≤ d) : ¬ RechtRe7LowerHolds 9 d :=
  not_lower_of_chain (p := 49) (q := 22) (r := 7) (s := -2) (c := 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) chain_nine (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hd

/-- The word applied step by step to the all-ones vector, last vector first, for `n = 10`. -/
def chain_ten : Fin 8 → Fin 10 → ℤ :=
  ![
    ![-24013263453046875, -15874526553046875, -7669129353046875, -636911853046875,
      4343956346953125, 6834390446953125, 6834390446953125, -7291040463984375, -7291040463984375,
      -7291040463984375],
    ![-43410143109375, -95431270921875, -45701590921875, -3082090921875, 27104989078125,
      42198529078125, 42198529078125, -43410143109375, -43410143109375, -43410143109375],
    ![-219650484375, -219650484375, -233538046875, 24761953125, 207713953125, 299189953125,
      299189953125, -219650484375, -219650484375, -219650484375],
    ![-907869375, -907869375, -907869375, 573418125, 1682218125, 2236618125, 2236618125,
      -907869375, -907869375, -907869375],
    ![-2496375, -2496375, -2496375, -2496375, 13201125, 16561125, 16561125, -2496375, -2496375,
      -2496375],
    ![2625, 2625, 2625, 2625, 2625, 118125, 118125, 2625, 2625, 2625],
    ![105, 105, 105, 105, 105, 105, 805, 105, 105, 105],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- The lower bound fails for `n = 10` in every dimension `d ≥ 10`. -/
theorem not_lower_ten {d : ℕ} (hd : 10 ≤ d) : ¬ RechtRe7LowerHolds 10 d :=
  not_lower_of_chain (p := 373) (q := 153) (r := 48) (s := -12) (c := 175)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) chain_ten (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hd

end AutoMath.RechtRe7
