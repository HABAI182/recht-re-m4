module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import AutoMath.RechtRe8.Bounds

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Symmetric examples with integer entries

An example consists of `n` integer matrices `G j` with rows and columns in a finite set `ι` and an
integer vector `u`. A permutation of the `n` indices is induced by a permutation of `ι` that fixes
`u`. The value of the quadratic form of a word at `u` is therefore the same for all octuples of
distinct indices, and one word determines the value of the average. The matrices are positive
semidefinite and their sum is `n * c`, so the average of the matrices `G j / c` is `1`.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace AutoMath.RechtRe8

variable {n d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Embedding into a larger dimension -/

/-- Coordinate isometry `ℂ ^ ι → ℂ ^ d`. -/
def V (e : ι ↪ Fin d) : Matrix (Fin d) ι ℂ := Matrix.of fun x k => if x = e k then 1 else 0

omit [Fintype ι] in
theorem V_iso (e : ι ↪ Fin d) : (V e)ᴴ * V e = 1 := by
  ext i j
  simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
    apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    ite_true, e.injective.eq_iff, eq_comm]

omit [DecidableEq ι] in
theorem V_mul (e : ι ↪ Fin d) (X Y : Matrix ι ι ℂ) :
    (V e * X * (V e)ᴴ) * (V e * Y * (V e)ᴴ) = V e * (X * Y) * (V e)ᴴ := by
  classical
  calc _ = V e * X * ((V e)ᴴ * V e) * Y * (V e)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [V_iso]; simp only [Matrix.mul_assoc, Matrix.mul_one]

omit [DecidableEq ι] in
theorem V_cancel (e : ι ↪ Fin d) (X : Matrix ι ι ℂ) : (V e)ᴴ * (V e * X * (V e)ᴴ) * V e = X := by
  classical
  calc _ = ((V e)ᴴ * V e) * X * ((V e)ᴴ * V e) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [V_iso, Matrix.one_mul, Matrix.mul_one]

omit [DecidableEq ι] in
theorem norm_V_mul [Nonempty ι] (e : ι ↪ Fin d) : ‖V e * (V e)ᴴ‖ = 1 := by
  classical
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (V e)
  rw [V_iso, CStarRing.norm_one] at h1
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (V e)ᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, ← h1] at h2
  exact h2

/-! ### One word determines the average -/

/-- The value of the quadratic form of an integer matrix. -/
def form (u : ι → ℤ) (X : Matrix ι ι ℤ) : ℤ := u ⬝ᵥ X.mulVec u

/-- The integer word of an octuple. -/
def word (G : Fin n → Matrix ι ι ℤ) (t : Fin 8 → Fin n) : Matrix ι ι ℤ :=
  G (t 0) * G (t 1) * G (t 2) * G (t 3) * G (t 4) * G (t 5) * G (t 6) * G (t 7)

/-- What is required of an example, besides the value of one word. -/
structure IsExample (G : Fin n → Matrix ι ι ℤ) (u : ι → ℤ) (c : ℤ) : Prop where
  eight_le : 8 ≤ n
  pos : 0 < c
  perm : ∀ σ : Equiv.Perm (Fin n), ∃ τ : Equiv.Perm ι,
    (∀ j, (G (σ j)).submatrix τ τ = G j) ∧ ∀ i, u (τ i) = u i
  psd : ∀ j, ((Int.castRingHom ℂ).mapMatrix (G j)).PosSemidef
  sum : ∑ j, G j = Matrix.diagonal fun _ => (n * c : ℤ)

/-- The vectors `x i` are obtained from `u = x 8` by applying the matrices one after the other. -/
def IsChain (G : Fin n → Matrix ι ι ℤ) (u : ι → ℤ) (hn : 8 ≤ n) (x : Fin 9 → ι → ℤ) : Prop :=
  x 8 = u ∧ ∀ i : Fin 8, (G (Fin.castLE hn i)).mulVec (x i.succ) = x i.castSucc

variable {G : Fin n → Matrix ι ι ℤ} {u : ι → ℤ} {c : ℤ}

omit [DecidableEq ι] in
theorem form_word_castLE (hn : 8 ≤ n) {x : Fin 9 → ι → ℤ} (hx : IsChain G u hn x) :
    form u (word G (Fin.castLE hn)) = u ⬝ᵥ x 0 := by
  obtain ⟨hx, h⟩ := hx
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  simp only [Fin.reduceSucc, Fin.reduceCastSucc] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [form, ← hx, word]
  simp only [← Matrix.mulVec_mulVec, h7, h6, h5, h4, h3, h2, h1, h0]

omit [DecidableEq ι] in
theorem form_submatrix (τ : Equiv.Perm ι) (hτ : ∀ i, u (τ i) = u i) (X : Matrix ι ι ℤ) :
    form u (X.submatrix τ τ) = form u X := by
  simp only [form, dotProduct, Matrix.mulVec, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp τ fun a => u a * ∑ b, X a b * u b]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp τ fun b => X (τ a) b * u b]
  simp only [hτ]

theorem form_word (H : IsExample G u c) {t : Fin 8 → Fin n} (ht : Function.Injective t) :
    form u (word G t) = form u (word G (Fin.castLE H.eight_le)) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin 8, σ (Fin.castLE H.eight_le i) = t i := by
    have := Equiv.Perm.isMultiplyPretransitive (Fin n) 8
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin n)) (Fin.castLEEmb H.eight_le)
      (⟨t, ht⟩ : Fin 8 ↪ Fin n)
    exact ⟨σ, fun i => DFunLike.congr_fun hσ i⟩
  obtain ⟨τ, h1, h2⟩ := H.perm σ
  have h : (word G t).submatrix τ τ = word G (Fin.castLE H.eight_le) := by
    simp only [word, ← hσ, ← Matrix.submatrix_mul_equiv _ _ _ τ, h1]
  rw [← h, form_submatrix τ h2]

/-- The matrices of the example, embedded into dimension `d`. -/
noncomputable def emb (e : ι ↪ Fin d) (G : Fin n → Matrix ι ι ℤ) (c : ℤ) (j : Fin n) :
    Matrix (Fin d) (Fin d) ℂ :=
  V e * ((c : ℝ)⁻¹ • (Int.castRingHom ℂ).mapMatrix (G j)) * (V e)ᴴ

theorem emb_posSemidef (H : IsExample G u c) (e : ι ↪ Fin d) (j : Fin n) :
    (emb e G c j).PosSemidef :=
  ((H.psd j).smul (inv_nonneg.mpr (Int.cast_nonneg H.pos.le))).mul_mul_conjTranspose_same (V e)

theorem norm_avgAll_emb [Nonempty ι] (H : IsExample G u c) (e : ι ↪ Fin d) :
    ‖avgAll n d (emb e G c)‖ = 1 := by
  have hc' : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr H.pos.ne'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := H.eight_le; omega)
  have h1 : (n : ℝ)⁻¹ • ∑ j, (c : ℝ)⁻¹ • (Int.castRingHom ℂ).mapMatrix (G j) = 1 := by
    simp only [← smul_sum, ← map_sum, H.sum, smul_smul]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Matrix.diagonal]
      field_simp
    · simp [Matrix.diagonal, hab]
  have h2 : avgAll n d (emb e G c) = V e * (V e)ᴴ := by
    have h3 : V e * (V e)ᴴ = V e * ((n : ℝ)⁻¹ • ∑ j,
        (c : ℝ)⁻¹ • (Int.castRingHom ℂ).mapMatrix (G j)) * (V e)ᴴ := by rw [h1, Matrix.mul_one]
    rw [h3, avgAll]
    simp only [emb, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  rw [h2, norm_V_mul]

/-- The value of the average over distinct octuples at the vector `u`. -/
theorem quad_emb (H : IsExample G u c) (e : ι ↪ Fin d) {w : ℤ}
    (hw : form u (word G (Fin.castLE H.eight_le)) = w) :
    (star fun i => ((u i : ℤ) : ℂ)) ⬝ᵥ
      ((V e)ᴴ * avgDistinct8 n d (emb e G c) * V e).mulVec (fun i => ((u i : ℤ) : ℂ)) =
        (((c : ℝ)⁻¹ ^ 8 * w : ℝ) : ℂ) := by
  have e1 : ∀ t : Fin 8 → Fin n, (V e)ᴴ * (List.ofFn fun i => emb e G c (t i)).prod * V e =
      ((c : ℝ)⁻¹ ^ 8) • (Int.castRingHom ℂ).mapMatrix (word G t) := by
    intro t
    rw [prod_eight]
    simp only [emb, V_mul, V_cancel, word, map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring
  have hu : (star fun i => ((u i : ℤ) : ℂ)) = Int.castRingHom ℂ ∘ u := by
    funext i
    simp
  have h1 : ∀ t : Fin 8 → Fin n, Function.Injective t →
      (star fun i => ((u i : ℤ) : ℂ)) ⬝ᵥ ((V e)ᴴ * (List.ofFn fun i => emb e G c (t i)).prod *
        V e).mulVec (fun i => ((u i : ℤ) : ℂ)) = ((c : ℝ)⁻¹ ^ 8) • ((w : ℤ) : ℂ) := by
    intro t ht
    have h2 : (Int.castRingHom ℂ).mapMatrix (word G t) *ᵥ (Int.castRingHom ℂ ∘ u) =
        Int.castRingHom ℂ ∘ (word G t).mulVec u := by
      funext i
      exact (RingHom.map_mulVec (Int.castRingHom ℂ) (word G t) u i).symm
    rw [e1, Matrix.smul_mulVec, dotProduct_smul, hu,
      show (fun i => ((u i : ℤ) : ℂ)) = Int.castRingHom ℂ ∘ u from rfl, h2,
      ← RingHom.map_dotProduct, ← hw, ← form_word H ht]
    rfl
  have h3 : (n.descFactorial 8 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr H.eight_le).ne'
  rw [avgDistinct8, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum,
    sum_congr rfl fun t ht => h1 t (mem_filter.mp ht).2, sum_const, card_injective,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ h3, Complex.real_smul]
  push_cast
  rfl

theorem quad_one (u : ι → ℤ) : (star fun i => ((u i : ℤ) : ℂ)) ⬝ᵥ
    (1 : Matrix ι ι ℂ).mulVec (fun i => ((u i : ℤ) : ℂ)) = ((u ⬝ᵥ u : ℤ) : ℂ) := by
  simp [dotProduct]

/-- The lower bound fails if one word has a sufficiently negative value. -/
theorem not_lower_of_example [Nonempty ι] (H : IsExample G u c) {x : Fin 9 → ι → ℤ}
    (hx : IsChain G u H.eight_le x) (hw : u ⬝ᵥ x 0 + (u ⬝ᵥ u) * c ^ 8 < 0)
    (hd : Fintype.card ι ≤ d) : ¬ RechtRe8LowerHolds n d := by
  intro h
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin d) := Function.Embedding.nonempty_of_card_le (by simpa using hd)
  have h1 := (h _ (emb_posSemidef H e)).conjTranspose_mul_mul_same (V e)
  rw [norm_avgAll_emb H e, one_pow, one_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    V_iso] at h1
  have h2 := h1.dotProduct_mulVec_nonneg (fun i => ((u i : ℤ) : ℂ))
  rw [Matrix.add_mulVec, dotProduct_add, quad_one, quad_emb H e (form_word_castLE _ hx),
    ← Complex.ofReal_intCast, ← Complex.ofReal_add, Complex.zero_le_real] at h2
  have hc' : (0 : ℝ) < c := Int.cast_pos.mpr H.pos
  have h3 := mul_nonneg (pow_nonneg hc'.le 8) h2
  rw [mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc'.ne', one_pow, one_mul] at h3
  have h4 : ((u ⬝ᵥ x 0 : ℤ) : ℝ) + ((u ⬝ᵥ u : ℤ) : ℝ) * c ^ 8 < 0 := by exact_mod_cast hw
  linarith

/-- The upper bound fails if one word has a sufficiently large value. -/
theorem not_upper_of_example [Nonempty ι] (H : IsExample G u c) {x : Fin 9 → ι → ℤ}
    (hx : IsChain G u H.eight_le x) (hw : (u ⬝ᵥ u) * c ^ 8 < u ⬝ᵥ x 0)
    (hd : Fintype.card ι ≤ d) : ¬ RechtRe8UpperHolds n d := by
  intro h
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin d) := Function.Embedding.nonempty_of_card_le (by simpa using hd)
  have h1 := (h _ (emb_posSemidef H e)).conjTranspose_mul_mul_same (V e)
  rw [norm_avgAll_emb H e, one_pow, one_smul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    V_iso] at h1
  have h2 := h1.dotProduct_mulVec_nonneg (fun i => ((u i : ℤ) : ℂ))
  rw [Matrix.sub_mulVec, dotProduct_sub, quad_one, quad_emb H e (form_word_castLE _ hx),
    ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.zero_le_real] at h2
  have hc' : (0 : ℝ) < c := Int.cast_pos.mpr H.pos
  have h3 := mul_nonneg (pow_nonneg hc'.le 8) h2
  rw [mul_sub, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc'.ne', one_pow, one_mul] at h3
  have h4 : ((u ⬝ᵥ u : ℤ) : ℝ) * c ^ 8 < ((u ⬝ᵥ x 0 : ℤ) : ℝ) := by exact_mod_cast hw
  linarith

/-! ### Four-valued matrices -/

/-- The integer matrix with index `j`: the diagonal entry is `p` at `j` and `q` elsewhere, the other
entries are `r` in the row and in the column `j` and `s` elsewhere. -/
def M (n : ℕ) (p q r s : ℤ) (j : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun a b =>
    if a = b then if a = j then p else q else if a = j ∨ b = j then r else s

variable {p q r s : ℤ}

theorem M_perm (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (M n p q r s (σ j)).submatrix σ σ = M n p q r s j := by
  ext a b
  simp only [M, Matrix.submatrix_apply, Matrix.of_apply, σ.injective.eq_iff]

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

theorem M_posSemidef_real (hp : 0 < p) (hs : s ≤ q) (hn : 1 < n)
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
theorem M_posSemidef (hp : 0 < p) (hs : s ≤ q) (hn : 1 < n)
    (h : (n - 1) * r ^ 2 ≤ p * (q - s + (n - 1) * s)) (j : Fin n) :
    ((Int.castRingHom ℂ).mapMatrix (M n p q r s j)).PosSemidef := by
  obtain ⟨X, hX⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (M_posSemidef_real hp hs hn h j).nonneg
  have e : (Int.castRingHom ℂ).mapMatrix (M n p q r s j) =
      (Complex.ofRealHom.mapMatrix X)ᴴ * Complex.ofRealHom.mapMatrix X := by
    have e1 : (Complex.ofRealHom.mapMatrix X)ᴴ = Complex.ofRealHom.mapMatrix (star X) := by
      ext a b
      simp [Matrix.star_eq_conjTranspose]
    rw [e1, ← map_mul, ← hX]
    ext a b
    simp
  rw [e]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- The lower bound fails for a family of four-valued matrices if one word has a sufficiently
negative sum of entries. -/
theorem not_lower_of_chain (hn : 8 ≤ n) (hc : 0 < c) (hp : 0 < p) (hs : s ≤ q)
    (h : (n - 1) * r ^ 2 ≤ p * (q - s + (n - 1) * s))
    (hsum : ∑ j, M n p q r s j = Matrix.diagonal fun _ => (n * c : ℤ)) (x : Fin 9 → Fin n → ℤ)
    (hx : IsChain (M n p q r s) (fun _ => 1) hn x)
    (hw : (fun _ => 1) ⬝ᵥ x 0 + ((fun _ : Fin n => (1 : ℤ)) ⬝ᵥ fun _ => 1) * c ^ 8 < 0)
    (hd : n ≤ d) : ¬ RechtRe8LowerHolds n d := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have H : IsExample (M n p q r s) (fun _ => 1) c :=
    ⟨hn, hc, fun σ => ⟨σ, M_perm σ, fun _ => rfl⟩, M_posSemidef hp hs (by omega) h, hsum⟩
  exact not_lower_of_example H hx hw (by rwa [Fintype.card_fin])

/-! ### Matrices with an additional pair space -/

/-- The pairs `a < b`. -/
abbrev Pr (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

theorem sum_pr {R : Type*} [AddCommMonoid R] (f : Fin n → Fin n → R) :
    ∑ p : Pr n, f p.1.1 p.1.2 = ∑ a, ∑ b, if a < b then f a b else 0 := by
  rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p.1 < p.2 then f p.1 p.2 else 0),
    ← sum_filter]
  exact (sum_subtype _ (fun p => by simp) fun p : Fin n × Fin n => f p.1 p.2).symm

/-- The action of a permutation on pairs. -/
def pairMap (σ : Equiv.Perm (Fin n)) (p : Pr n) : Pr n :=
  if h : σ p.1.1 < σ p.1.2 then ⟨(σ p.1.1, σ p.1.2), h⟩ else
    ⟨(σ p.1.2, σ p.1.1), lt_of_le_of_ne (not_lt.mp h) fun h' => p.2.ne' (σ.injective h')⟩

theorem pairMap_eq (σ : Equiv.Perm (Fin n)) (p : Pr n) :
    ((pairMap σ p).1.1 = σ p.1.1 ∧ (pairMap σ p).1.2 = σ p.1.2) ∨
      ((pairMap σ p).1.1 = σ p.1.2 ∧ (pairMap σ p).1.2 = σ p.1.1) := by
  rw [pairMap]
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem pairMap_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (pairMap σ) := by
  intro p p' h
  have h1 := pairMap_eq σ p
  have h2 := pairMap_eq σ p'
  rw [h] at h1
  have hp := p.2
  have hp' := p'.2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Subtype.ext (Prod.ext (σ.injective (h1.1.symm.trans h2.1))
      (σ.injective (h1.2.symm.trans h2.2)))
  · have e1 := σ.injective (h1.1.symm.trans h2.1)
    have e2 := σ.injective (h1.2.symm.trans h2.2)
    rw [e1, e2] at hp
    exact absurd hp hp'.not_gt
  · have e1 := σ.injective (h1.1.symm.trans h2.1)
    have e2 := σ.injective (h1.2.symm.trans h2.2)
    rw [e1, e2] at hp
    exact absurd hp hp'.not_gt
  · exact Subtype.ext (Prod.ext (σ.injective (h1.2.symm.trans h2.2))
      (σ.injective (h1.1.symm.trans h2.1)))

/-- The permutation of the pairs. -/
noncomputable def pairPerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Pr n) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (pairMap_injective σ))

/-- The entry of the matrix with index `j` in the row of the pair `a, b` and the column `l`. -/
def wE (w₀ w₁ w₂ : ℤ) (j a b l : Fin n) : ℤ :=
  if l = j then 0 else if (j = a ∨ j = b) ∧ (l = a ∨ l = b) then w₂ else
    if (j = a ∨ j = b) ∨ l = a ∨ l = b then w₁ else w₀

/-- The block between the coordinates and the pairs. -/
def W (n : ℕ) (w₀ w₁ w₂ : ℤ) (j : Fin n) : Matrix (Pr n) (Fin n) ℤ :=
  Matrix.of fun p l => wE w₀ w₁ w₂ j p.1.1 p.1.2 l

/-- The matrices of the examples for the upper bound. -/
def upG (n : ℕ) (p q r s c w₀ w₁ w₂ : ℤ) (j : Fin n) : Matrix (Fin n ⊕ Pr n) (Fin n ⊕ Pr n) ℤ :=
  Matrix.fromBlocks (M n p q r s j) (W n w₀ w₁ w₂ j)ᵀ (W n w₀ w₁ w₂ j) (Matrix.diagonal fun _ => c)

/-- The all-ones vector on the coordinates. -/
def upU (n : ℕ) : Fin n ⊕ Pr n → ℤ := Sum.elim (fun _ => 1) fun _ => 0

/-- A vector on coordinates and pairs. -/
def upX (v : Fin n → ℤ) (T : Fin n → Fin n → ℤ) : Fin n ⊕ Pr n → ℤ :=
  Sum.elim v fun p => T p.1.1 p.1.2

variable {w₀ w₁ w₂ : ℤ}

theorem W_perm (σ : Equiv.Perm (Fin n)) (j : Fin n) (p : Pr n) (l : Fin n) :
    W n w₀ w₁ w₂ (σ j) (pairPerm σ p) (σ l) = W n w₀ w₁ w₂ j p l := by
  have h : ∀ k : Fin n, (σ k = (pairMap σ p).1.1 ∨ σ k = (pairMap σ p).1.2) ↔
      (k = p.1.1 ∨ k = p.1.2) := by
    intro k
    rcases pairMap_eq σ p with h | h
    · rw [h.1, h.2, σ.injective.eq_iff, σ.injective.eq_iff]
    · rw [h.1, h.2, σ.injective.eq_iff, σ.injective.eq_iff, or_comm]
  change wE w₀ w₁ w₂ (σ j) (pairMap σ p).1.1 (pairMap σ p).1.2 (σ l) = _
  simp only [W, Matrix.of_apply, wE, h, σ.injective.eq_iff]

theorem upG_perm (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (upG n p q r s c w₀ w₁ w₂ (σ j)).submatrix (Equiv.sumCongr σ (pairPerm σ))
      (Equiv.sumCongr σ (pairPerm σ)) = upG n p q r s c w₀ w₁ w₂ j := by
  ext a b
  rcases a with a | a <;> rcases b with b | b
  · exact congrFun (congrFun (M_perm σ j) a) b
  · exact W_perm σ j b a
  · exact W_perm σ j a b
  · simp [upG, Matrix.diagonal_apply]

/-- The matrix with index `j` is positive semidefinite if the Schur complement of the pair block is
four-valued and positive semidefinite. -/
theorem upG_posSemidef {P Q R S : ℤ} (hc : 0 < c) (hP : 0 < P) (hS : S ≤ Q) (hn : 1 < n)
    (h : (n - 1) * R ^ 2 ≤ P * (Q - S + (n - 1) * S)) (j : Fin n)
    (hW : ∀ a b, (∑ x, ∑ y, if x < y then wE w₀ w₁ w₂ j x y a * wE w₀ w₁ w₂ j x y b else 0) +
      M n P Q R S j a b = c * M n p q r s j a b) :
    ((Int.castRingHom ℂ).mapMatrix (upG n p q r s c w₀ w₁ w₂ j)).PosSemidef := by
  let K : Matrix (Pr n) (Fin n ⊕ Pr n) ℤ :=
    Matrix.fromCols (W n w₀ w₁ w₂ j) (Matrix.diagonal fun _ => c)
  let E : Matrix (Fin n) (Fin n ⊕ Pr n) ℤ := Matrix.fromCols 1 0
  have hWW : (W n w₀ w₁ w₂ j)ᵀ * W n w₀ w₁ w₂ j + M n P Q R S j = c • M n p q r s j := by
    ext a b
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hW a b, ← sum_pr, Matrix.mul_apply]
    rfl
  have e : c • upG n p q r s c w₀ w₁ w₂ j = Kᵀ * K + Eᵀ * M n P Q R S j * E := by
    have hE : Eᵀ * M n P Q R S j * E = Matrix.fromBlocks (M n P Q R S j) 0 0 0 := by
      rw [Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
      simp
    rw [hE, Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_add, hWW,
      upG, Matrix.fromBlocks_smul]
    congr 1 <;> ext a b <;> rw [Matrix.smul_apply, smul_eq_mul]
    · simp [mul_comm]
    · simp
    · simp [Matrix.diagonal_apply]
  have hT : ∀ {α β : Type} (X : Matrix α β ℤ),
      (Xᵀ).map (Int.castRingHom ℂ) = (X.map (Int.castRingHom ℂ))ᴴ := by
    intro α β X
    ext a b
    simp
  have e' : (Int.castRingHom ℂ).mapMatrix (upG n p q r s c w₀ w₁ w₂ j) =
      (c : ℝ)⁻¹ • ((K.map (Int.castRingHom ℂ))ᴴ * K.map (Int.castRingHom ℂ) +
        (E.map (Int.castRingHom ℂ))ᴴ * (Int.castRingHom ℂ).mapMatrix (M n P Q R S j) *
          E.map (Int.castRingHom ℂ)) := by
    have h1 := congrArg (Matrix.map · (Int.castRingHom ℂ)) e
    simp only [Matrix.map_add _ (map_add (Int.castRingHom ℂ)), Matrix.map_mul, hT] at h1
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, ← h1]
    ext a b
    have hc' : (c : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      map_mul, eq_intCast, eq_intCast, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_intCast, inv_mul_cancel_left₀ hc']
  rw [e']
  exact ((Matrix.posSemidef_conjTranspose_mul_self _).add
    ((M_posSemidef hP hS hn h j).conjTranspose_mul_mul_same _)).smul
      (inv_nonneg.mpr (Int.cast_nonneg hc.le))

/-- The upper bound fails for a family with a pair space if one word has a sufficiently large sum
of entries. The check of the Schur complement is needed for one index only. -/
theorem not_upper_of_chain {P Q R S : ℤ} (hn : 8 ≤ n) (hc : 0 < c) (hP : 0 < P) (hS : S ≤ Q)
    (h : (n - 1) * R ^ 2 ≤ P * (Q - S + (n - 1) * S)) (j₀ : Fin n)
    (hW : ∀ a b, (∑ x, ∑ y, if x < y then wE w₀ w₁ w₂ j₀ x y a * wE w₀ w₁ w₂ j₀ x y b else 0) +
      M n P Q R S j₀ a b = c * M n p q r s j₀ a b)
    (hsum : ∑ j, M n p q r s j = Matrix.diagonal fun _ => (n * c : ℤ))
    (hsumW : ∀ a b l : Fin n, a < b → ∑ j, wE w₀ w₁ w₂ j a b l = 0)
    (v : Fin 9 → Fin n → ℤ) (T : Fin 9 → Fin n → Fin n → ℤ) (hv : v 8 = fun _ => 1)
    (hT : T 8 = fun _ _ => 0)
    (h1 : ∀ (i : Fin 8) (a : Fin n), ∑ b, M n p q r s (Fin.castLE hn i) a b * v i.succ b +
      (∑ x, ∑ y, if x < y then wE w₀ w₁ w₂ (Fin.castLE hn i) x y a * T i.succ x y else 0) =
        v i.castSucc a)
    (h2 : ∀ (i : Fin 8) (a b : Fin n), a < b →
      ∑ l, wE w₀ w₁ w₂ (Fin.castLE hn i) a b l * v i.succ l + c * T i.succ a b =
        T i.castSucc a b)
    (hw : n * c ^ 8 < ∑ a, v 0 a) (hd : Fintype.card (Fin n ⊕ Pr n) ≤ d) :
    ¬ RechtRe8UpperHolds n d := by
  have : Nonempty (Fin n ⊕ Pr n) := ⟨Sum.inl j₀⟩
  have hperm : ∀ σ : Equiv.Perm (Fin n), ∃ τ : Equiv.Perm (Fin n ⊕ Pr n),
      (∀ j, (upG n p q r s c w₀ w₁ w₂ (σ j)).submatrix τ τ = upG n p q r s c w₀ w₁ w₂ j) ∧
        ∀ i, upU n (τ i) = upU n i := fun σ =>
    ⟨Equiv.sumCongr σ (pairPerm σ), upG_perm σ, fun i => by cases i <;> rfl⟩
  have H : IsExample (upG n p q r s c w₀ w₁ w₂) (upU n) c := by
    refine ⟨hn, hc, hperm, fun j => ?_, ?_⟩
    · obtain ⟨τ, hτ, -⟩ := hperm (Equiv.swap j j₀)
      have h3 := (upG_posSemidef hc hP hS (by omega) h j₀ hW).submatrix τ
      rw [← hτ j, Equiv.swap_apply_left]
      exact h3
    · ext a b
      rw [Matrix.sum_apply]
      rcases a with a | a <;> rcases b with b | b
      · have h3 := congrFun (congrFun hsum a) b
        rw [Matrix.sum_apply] at h3
        simpa [upG, Matrix.diagonal_apply] using h3
      · simpa [upG, W, Matrix.diagonal_apply] using hsumW b.1.1 b.1.2 a b.2
      · simpa [upG, W, Matrix.diagonal_apply] using hsumW a.1.1 a.1.2 b a.2
      · simp only [upG, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, sum_const, card_univ,
          Fintype.card_fin, Sum.inr.injEq]
        split_ifs <;> simp
  refine not_upper_of_example H (x := fun i => upX (v i) (T i)) ⟨?_, fun i => ?_⟩ ?_ hd
  · simp only [hv, hT]
    rfl
  · funext a
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rcases a with a | a
    · refine Eq.trans ?_ (h1 i a)
      rw [← sum_pr]
      rfl
    · refine Eq.trans ?_ (h2 i a.1.1 a.1.2 a.2)
      congr 1
      simp only [upG, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, ite_mul, zero_mul,
        sum_ite_eq, mem_univ, ite_true]
      rfl
  · simp only [dotProduct, Fintype.sum_sum_type, upU, upX, Sum.elim_inl, Sum.elim_inr, one_mul,
      zero_mul, sum_const_zero, add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact hw

end AutoMath.RechtRe8
