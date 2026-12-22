module

public import AutoMath.WeakVar77.Statement

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Failure of the second Recht–Ré inequality for `k = n = 7`

The seven matrices `B j` are permuted among themselves by the simultaneous permutations of rows and
columns.

* The sum over all tuples is computed by a recursion of seven steps on the span of the identity `1`
  and the all-ones matrix `J`. It is `α • 1 + β • J` with `β ≤ 0 ≤ α + 7 * β`, so its norm is at
  most `α` on the whole space.
* The sum of all entries of `wordProd B t` is the same for every injective `t`, by the permutation
  symmetry. For `t = id` it is the squared length of a vector obtained in seven steps.

A coordinate isometry carries the example to every dimension `d ≥ 7`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace AutoMath.WeakVar77

/-! ### Words -/

section Words

variable {n k d : ℕ}

theorem wordProd_zero (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : Fin 0 → Fin n) :
    wordProd A t = 1 := by
  simp [wordProd]

theorem wordProd_succ (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : Fin (k + 1) → Fin n) :
    wordProd A t =
      A (t (Fin.last k)) * wordProd A (fun i => t i.castSucc) * A (t (Fin.last k)) := by
  simp only [wordProd, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
    List.prod_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_singleton,
    Matrix.mul_assoc]

/-- Recursion for the sum over all tuples. -/
theorem sum_wordProd_succ (A : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    ∑ t : Fin (k + 1) → Fin n, wordProd A t =
      ∑ j, A j * (∑ t : Fin k → Fin n, wordProd A t) * A j := by
  rw [← (Fin.snocEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [wordProd_succ, Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc, Finset.mul_sum,
    Finset.sum_mul]

theorem wordProd_smul (c : ℝ) (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : Fin k → Fin n) :
    wordProd (fun i => c • A i) t = (c ^ 2) ^ k • wordProd A t := by
  induction k with
  | zero => simp [wordProd_zero]
  | succ k ih =>
    rw [wordProd_succ, ih, wordProd_succ A]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring

/-- A simultaneous permutation of rows and columns that permutes the matrices permutes the words. -/
theorem wordProd_perm (A : Fin n → Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (hA : ∀ j, (A (σ j)).submatrix σ σ = A j) (t : Fin k → Fin n) :
    (wordProd A fun i => σ (t i)).submatrix σ σ = wordProd A t := by
  induction k with
  | zero => simp only [wordProd_zero, Matrix.submatrix_one_equiv]
  | succ k ih =>
    rw [wordProd_succ, wordProd_succ A t, ← Matrix.submatrix_mul_equiv _ _ _ σ,
      ← Matrix.submatrix_mul_equiv _ _ _ σ, ih, hA]

/-- One step of the quadratic form of a word. -/
theorem quad_succ (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ j, (A j).transpose = A j)
    (t : Fin (k + 1) → Fin n) (x : Fin d → ℝ) :
    x ⬝ᵥ (wordProd A t).mulVec x =
      (A (t (Fin.last k))).mulVec x ⬝ᵥ
        (wordProd A fun i => t i.castSucc).mulVec ((A (t (Fin.last k))).mulVec x) := by
  rw [wordProd_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hA]

end Words

/-! ### The seven matrices -/

/-- The integer matrices `980 * B j`. -/
def M (j : Fin 7) : Matrix (Fin 7) (Fin 7) ℤ :=
  Matrix.of fun a b =>
    if a = b then if a = j then 1166 else 851 else if a = j ∨ b = j then 200 else -129

/-- The integer matrices `M j`, as real matrices. -/
noncomputable def R (j : Fin 7) : Matrix (Fin 7) (Fin 7) ℝ := (Int.castRingHom ℝ).mapMatrix (M j)

/-- The seven matrices of the example. -/
noncomputable def B (j : Fin 7) : Matrix (Fin 7) (Fin 7) ℝ := (980 : ℝ)⁻¹ • R j

/-- The all-ones matrix. -/
def J : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of fun _ _ => 1

/-- In terms of `f a = δ a j - 1 / 7`, the matrix `B j` is
`1 + (7/10 - 1) (J / 7 + (7/6) f fᵀ) + (2/7) (1 fᵀ + f 1ᵀ)`. -/
theorem B_apply (j a b : Fin 7) :
    B j a b = (if a = b then 1 else 0) +
      (7 / 10 - 1) * (1 / 7 + 7 / 6 * ((if a = j then 1 else 0) - 1 / 7) *
        ((if b = j then 1 else 0) - 1 / 7)) +
      2 / 7 * (((if a = j then 1 else 0) - 1 / 7) + ((if b = j then 1 else 0) - 1 / 7)) := by
  have h : B j a b = 980⁻¹ * ((M j a b : ℤ) : ℝ) := rfl
  rw [h, M, Matrix.of_apply]
  by_cases h1 : a = j <;> by_cases h2 : b = j <;> by_cases h3 : a = b <;>
    simp_all <;> norm_num

theorem R_transpose (j : Fin 7) : (R j).transpose = R j := by
  have h : ∀ j, (M j).transpose = M j := by decide +kernel
  exact congrArg (Int.castRingHom ℝ).mapMatrix (h j)

theorem M_perm (σ : Equiv.Perm (Fin 7)) (j a b : Fin 7) : M (σ j) (σ a) (σ b) = M j a b := by
  simp only [M, Matrix.of_apply, σ.injective.eq_iff]

theorem R_perm (σ : Equiv.Perm (Fin 7)) (j : Fin 7) : (R (σ j)).submatrix σ σ = R j := by
  ext a b
  exact congrArg (Int.cast : ℤ → ℝ) (M_perm σ j a b)

theorem R_zero_posSemidef : (R 0).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (R_transpose 0) fun x => ?_
  have h : star x ⬝ᵥ (R 0).mulVec x = 1166 * x 0 ^ 2 +
      400 * x 0 * (x 1 + x 2 + x 3 + x 4 + x 5 + x 6) +
      980 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2) -
      129 * (x 1 + x 2 + x 3 + x 4 + x 5 + x 6) ^ 2 := by
    have e : ∀ a b, R 0 a b = ((M 0 a b : ℤ) : ℝ) := fun _ _ => rfl
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, e, M]
    ring
  rw [h]
  nlinarith [sq_nonneg (1166 * x 0 + 200 * (x 1 + x 2 + x 3 + x 4 + x 5 + x 6)),
    sq_nonneg (x 1 + x 2 + x 3 + x 4 + x 5 + x 6), sq_nonneg (x 1 - x 2), sq_nonneg (x 1 - x 3),
    sq_nonneg (x 1 - x 4), sq_nonneg (x 1 - x 5), sq_nonneg (x 1 - x 6), sq_nonneg (x 2 - x 3),
    sq_nonneg (x 2 - x 4), sq_nonneg (x 2 - x 5), sq_nonneg (x 2 - x 6), sq_nonneg (x 3 - x 4),
    sq_nonneg (x 3 - x 5), sq_nonneg (x 3 - x 6), sq_nonneg (x 4 - x 5), sq_nonneg (x 4 - x 6),
    sq_nonneg (x 5 - x 6)]

theorem B_posSemidef (j : Fin 7) : (B j).PosSemidef := by
  have h := R_perm (Equiv.swap 0 j) j
  rw [Equiv.swap_apply_right] at h
  exact (h ▸ R_zero_posSemidef.submatrix _).smul (by norm_num)

/-! ### The average with replacement -/

theorem sum_R_mul_R : ∑ j, R j * R j = (6700162 : ℝ) • 1 + (-16170 : ℝ) • J := by
  have h : ∑ j, M j * M j = Matrix.of fun a b => if a = b then 6683992 else -16170 := by
    decide +kernel
  simp only [R, ← map_mul, ← map_sum]
  rw [h]
  ext a b
  by_cases hab : a = b
  · simp [J, hab]
    norm_num
  · simp [J, hab]

theorem sum_R_mul_J_mul_R :
    ∑ j, R j * J * R j = (3841600 : ℝ) • 1 + (2745372 : ℝ) • J := by
  have hJ : J = (Int.castRingHom ℝ).mapMatrix (Matrix.of fun _ _ => 1) := by
    ext a b
    simp [J]
  have h : ∑ j, M j * (Matrix.of fun _ _ => 1 : Matrix (Fin 7) (Fin 7) ℤ) * M j =
      Matrix.of fun a b => if a = b then 6586972 else 2745372 := by
    decide +kernel
  have e : ∑ j, R j * J * R j = (Int.castRingHom ℝ).mapMatrix
      (∑ j, M j * (Matrix.of fun _ _ => 1 : Matrix (Fin 7) (Fin 7) ℤ) * M j) := by
    simp only [hJ, R, map_mul, map_sum]
  rw [e, h]
  ext a b
  by_cases hab : a = b
  · simp [J, hab]
    norm_num
  · simp [J, hab]

/-- One step of the recursion on the span of `1` and `J`. -/
theorem sum_step {k : ℕ} {a b a' b' : ℝ}
    (h : ∑ t : Fin k → Fin 7, wordProd R t = a • (1 : Matrix (Fin 7) (Fin 7) ℝ) + b • J)
    (ha : a * 6700162 + b * 3841600 = a') (hb : a * -16170 + b * 2745372 = b') :
    ∑ t : Fin (k + 1) → Fin 7, wordProd R t =
      a' • (1 : Matrix (Fin 7) (Fin 7) ℝ) + b' • J := by
  have e : ∀ j, R j * (a • (1 : Matrix (Fin 7) (Fin 7) ℝ) + b • J) * R j =
      a • (R j * R j) + b • (R j * J * R j) := fun j => by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [sum_wordProd_succ, h]
  simp only [e, Finset.sum_add_distrib, ← Finset.smul_sum, sum_R_mul_R, sum_R_mul_J_mul_R]
  rw [← ha, ← hb]
  module

theorem sum_wordProd_R : ∑ t : Fin 7 → Fin 7, wordProd R t =
    (598648613906083689269516266436887149891811451008 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) +
      (-2452478917938508820358496585022285969651391360 : ℝ) • J := by
  have h0 : ∑ t : Fin 0 → Fin 7, wordProd R t =
      (1 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) + (0 : ℝ) • J := by
    simp [wordProd_zero]
  have h1 := sum_step h0 rfl rfl
  have h2 := sum_step h1 rfl rfl
  have h3 := sum_step h2 rfl rfl
  have h4 := sum_step h3 rfl rfl
  have h5 := sum_step h4 rfl rfl
  have h6 := sum_step h5 rfl rfl
  exact sum_step h6 (by norm_num) (by norm_num)

/-- The norm of `α • 1 + β • J` is at most `α` when `β ≤ 0 ≤ α + 7 * β`. -/
theorem norm_smul_one_add_smul_J_le {α β : ℝ} (hβ : β ≤ 0) (h : 0 ≤ α + 7 * β) :
    ‖α • (1 : Matrix (Fin 7) (Fin 7) ℝ) + β • J‖ ≤ α := by
  have hN : ‖(7 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J‖ ≤ 7 := by
    have hJJ : J * J = (7 : ℝ) • J := by
      ext a b
      simp [J, Matrix.mul_apply]
    have hJt : J.conjTranspose = J := by
      ext a b
      simp [J]
    have hs : ((7 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J).conjTranspose *
        ((7 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J) =
        (7 : ℝ) • ((7 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hJt,
        star_trivial]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hJJ]
      module
    have h2 := Matrix.l2_opNorm_conjTranspose_mul_self
      ((7 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J)
    rw [hs, norm_smul, Real.norm_of_nonneg (by norm_num)] at h2
    nlinarith [norm_nonneg ((7 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J)]
  have e : α • (1 : Matrix (Fin 7) (Fin 7) ℝ) + β • J =
      (α + 7 * β) • (1 : Matrix (Fin 7) (Fin 7) ℝ) +
        (-β) • ((7 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J) := by
    module
  calc _ ≤ ‖(α + 7 * β) • (1 : Matrix (Fin 7) (Fin 7) ℝ)‖ +
        ‖(-β) • ((7 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J)‖ := e ▸ norm_add_le _ _
    _ = (α + 7 * β) + -β * ‖(7 : ℝ) • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J‖ := by
      rw [norm_smul, norm_smul, CStarRing.norm_one, Real.norm_of_nonneg h,
        Real.norm_of_nonneg (neg_nonneg.mpr hβ), mul_one]
    _ ≤ (α + 7 * β) + -β * 7 := by
      gcongr
      exact neg_nonneg.mpr hβ
    _ = α := by ring

/-- Upper bound for the average with replacement, on the whole space. -/
theorem norm_E_wr_le :
    ‖E_wr 7 7 7 B‖ ≤ 8373425705724868418913806423 / 8681255332467200000000000000 := by
  have h : E_wr 7 7 7 B =
      (8373425705724868418913806423 / 8681255332467200000000000000 : ℝ) •
          (1 : Matrix (Fin 7) (Fin 7) ℝ) +
        (-2452478917938508820358496585022285969651391360 / (980 ^ 14 * 7 ^ 7) : ℝ) • J := by
    have hB : ∀ t : Fin 7 → Fin 7, wordProd B t = ((980 : ℝ)⁻¹ ^ 2) ^ 7 • wordProd R t :=
      fun t => wordProd_smul _ R t
    simp only [E_wr, hB, ← Finset.smul_sum, sum_wordProd_R, smul_add, smul_smul]
    congr 2 <;> norm_num
  rw [h]
  exact norm_smul_one_add_smul_J_le (by norm_num) (by norm_num)

/-! ### The average without replacement -/

/-- One step of the quadratic form of a word, in integers. -/
theorem quad_step {k : ℕ} {t : Fin (k + 1) → Fin 7} {x y : Fin 7 → ℤ} {q : ℝ}
    (h : (M (t (Fin.last k))).mulVec x = y)
    (hq : (fun a => (y a : ℝ)) ⬝ᵥ
      (wordProd R fun i => t i.castSucc).mulVec (fun a => (y a : ℝ)) = q) :
    (fun a => (x a : ℝ)) ⬝ᵥ (wordProd R t).mulVec (fun a => (x a : ℝ)) = q := by
  have e : (R (t (Fin.last k))).mulVec (fun a => (x a : ℝ)) = fun a => (y a : ℝ) := by
    ext a
    rw [← h]
    exact ((Int.castRingHom ℝ).map_mulVec _ _ a).symm
  rw [quad_succ R R_transpose, e, hq]

/-- The sum of all entries of the word for the identity. -/
theorem quad_id : (fun _ => ((1 : ℤ) : ℝ)) ⬝ᵥ
    (wordProd R fun i : Fin 7 => i).mulVec (fun _ => ((1 : ℤ) : ℝ)) =
      5131018168495171629555872497889806484803712 := by
  refine quad_step (y := ![406, 406, 406, 406, 406, 406, 2366]) (by decide +kernel) ?_
  refine quad_step (y := ![-88004, -88004, -88004, -88004, -88004, 1352596, 1832796])
    (by decide +kernel) ?_
  refine quad_step (y := ![-469350224, -469350224, -469350224, -469350224, 464062536, 942437776,
    1413033776]) (by decide +kernel) ?_
  refine quad_step (y := ![-735914624984, -735914624984, -735914624984, -264965677984,
    178829879816, 647637615016, 1108821695016]) (by decide +kernel) ?_
  refine quad_step (y := ![-893985017265704, -893985017265704, -818377600352144,
    -432455049205704, 2464597438296, 461896177934296, 913856576334296]) (by decide +kernel) ?_
  refine quad_step (y := ![-956010879723481064, -1195706593155143664, -881915611148192264,
    -503711511024681064, -77490257313561064, 372752691572518936, 815673882004518936])
    (by decide +kernel) ?_
  refine quad_step (y := ![-1408788165570486957424, -1173313372757411319784,
    -865798210390598947784, -495158192269557971784, -77461363632660371784,
    363776726275698028216, 797839492899058028216]) (by decide +kernel) ?_
  rw [wordProd_zero, Matrix.one_mulVec]
  simp [dotProduct, Fin.sum_univ_succ]
  norm_num

/-- The sum of all entries is the same for all words with pairwise distinct letters. -/
theorem quad_injective (t : Fin 7 → Fin 7) (ht : Function.Injective t) :
    (1 : Fin 7 → ℝ) ⬝ᵥ (wordProd R t).mulVec 1 =
      5131018168495171629555872497889806484803712 := by
  have e : ∀ X : Matrix (Fin 7) (Fin 7) ℝ, (1 : Fin 7 → ℝ) ⬝ᵥ X.mulVec 1 = ∑ a, ∑ b, X a b :=
    fun X => by simp [dotProduct, Matrix.mulVec]
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 7), ∀ i, σ i = t i :=
    ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp ht), fun _ => rfl⟩
  have h := wordProd_perm R σ (R_perm σ) fun i : Fin 7 => i
  simp only [hσ] at h
  have h1 := quad_id
  simp only [Int.cast_one] at h1
  rw [← h1, ← h]
  change _ = (1 : Fin 7 → ℝ) ⬝ᵥ Matrix.mulVec _ 1
  rw [e, e, ← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun a _ => (Equiv.sum_comp σ _).symm

theorem one_dotProduct_mulVec_one_le (X : Matrix (Fin 7) (Fin 7) ℝ) :
    (1 : Fin 7 → ℝ) ⬝ᵥ X.mulVec 1 ≤ 7 * ‖X‖ := by
  have hu : ‖WithLp.toLp 2 (1 : Fin 7 → ℝ)‖ * ‖WithLp.toLp 2 (1 : Fin 7 → ℝ)‖ = 7 := by
    rw [← sq, EuclideanSpace.norm_sq_eq]
    simp
  have h1 := real_inner_le_norm (WithLp.toLp 2 (1 : Fin 7 → ℝ))
    (Matrix.toEuclideanCLM (𝕜 := ℝ) X (WithLp.toLp 2 1))
  have h2 := (Matrix.toEuclideanCLM (𝕜 := ℝ) X).le_opNorm (WithLp.toLp 2 (1 : Fin 7 → ℝ))
  rw [Matrix.inner_toEuclideanCLM] at h1
  rw [Matrix.l2_opNorm_toEuclideanCLM] at h2
  calc _ ≤ _ := h1
    _ ≤ ‖WithLp.toLp 2 (1 : Fin 7 → ℝ)‖ * (‖X‖ * ‖WithLp.toLp 2 (1 : Fin 7 → ℝ)‖) := by gcongr
    _ = 7 * ‖X‖ := by rw [← hu]; ring

/-- Lower bound for the average without replacement, from the all-ones vector. -/
theorem le_norm_E_wo :
    8443509232563857478522988903 / 8681255332467200000000000000 ≤ ‖E_wo 7 7 7 B‖ := by
  have h : (1 : Fin 7 → ℝ) ⬝ᵥ (E_wo 7 7 7 B).mulVec 1 =
      7 * (8443509232563857478522988903 / 8681255332467200000000000000) := by
    have hB : ∀ t : Fin 7 → Fin 7, wordProd B t = ((980 : ℝ)⁻¹ ^ 2) ^ 7 • wordProd R t :=
      fun t => wordProd_smul _ R t
    simp only [E_wo, hB, ← Finset.smul_sum, Matrix.smul_mulVec, Matrix.sum_mulVec,
      dotProduct_smul, dotProduct_sum]
    rw [Finset.sum_congr rfl fun t ht => quad_injective t (Finset.mem_filter.mp ht).2,
      Finset.sum_const, card_injective]
    simp [Nat.descFactorial]
    norm_num
  have := one_dotProduct_mulVec_one_le (E_wo 7 7 7 B)
  linarith

theorem B_strict : ‖E_wr 7 7 7 B‖ < ‖E_wo 7 7 7 B‖ :=
  norm_E_wr_le.trans_lt (lt_of_lt_of_le (by norm_num) le_norm_E_wo)

/-! ### Larger dimensions -/

section Embedding

variable {n k m d : ℕ}

/-- Coordinate isometry `ℝ ^ m → ℝ ^ d`. -/
def V (h : m ≤ d) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun x k => if x = Fin.castLE h k then 1 else 0

theorem V_iso (h : m ≤ d) : (V h).conjTranspose * V h = 1 := by
  ext i j
  simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
    star_trivial, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Fin.ext_iff, Fin.val_castLE, eq_comm]

theorem V_mul (h : m ≤ d) (X Y : Matrix (Fin m) (Fin m) ℝ) :
    (V h * X * (V h).conjTranspose) * (V h * Y * (V h).conjTranspose) =
      V h * (X * Y) * (V h).conjTranspose := by
  calc _ = V h * X * ((V h).conjTranspose * V h) * Y * (V h).conjTranspose := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [V_iso]; simp only [Matrix.mul_assoc, Matrix.mul_one]

theorem norm_V_conj (hm : 0 < m) (h : m ≤ d) (X : Matrix (Fin m) (Fin m) ℝ) :
    ‖V h * X * (V h).conjTranspose‖ = ‖X‖ := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hV : ‖V h‖ = 1 := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (V h)
    rw [V_iso, CStarRing.norm_one] at h1
    nlinarith [norm_nonneg (V h)]
  have hV' : ‖(V h).conjTranspose‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose, hV]
  have bound : ∀ {a b c e : ℕ} (P : Matrix (Fin a) (Fin b) ℝ) (Y : Matrix (Fin b) (Fin c) ℝ)
      (Q : Matrix (Fin c) (Fin e) ℝ), ‖P‖ = 1 → ‖Q‖ = 1 → ‖P * Y * Q‖ ≤ ‖Y‖ := by
    intro a b c e P Y Q hP hQ
    calc _ ≤ ‖P * Y‖ * ‖Q‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖P‖ * ‖Y‖ * ‖Q‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ = ‖Y‖ := by rw [hP, hQ, one_mul, mul_one]
  refine le_antisymm (bound _ _ _ hV hV') ?_
  have e : (V h).conjTranspose * (V h * X * (V h).conjTranspose) * V h = X := by
    calc _ = ((V h).conjTranspose * V h) * X * ((V h).conjTranspose * V h) := by
          simp only [Matrix.mul_assoc]
      _ = X := by rw [V_iso, Matrix.one_mul, Matrix.mul_one]
  have h2 := bound _ (V h * X * (V h).conjTranspose) _ hV' hV
  rwa [e] at h2

theorem wordProd_V_conj (h : m ≤ d) (A : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (t : Fin (k + 1) → Fin n) :
    wordProd (fun i => V h * A i * (V h).conjTranspose) t =
      V h * wordProd A t * (V h).conjTranspose := by
  induction k with
  | zero => simp only [wordProd_succ, wordProd_zero, Matrix.mul_one, V_mul]
  | succ k ih => rw [wordProd_succ, ih, V_mul, V_mul, ← wordProd_succ]

/-- A failure in dimension `m` gives a failure in every dimension `d ≥ m`. -/
theorem not_holds_of_le (hm : 0 < m) (h : m ≤ d) (A : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (hA : ∀ i, (A i).PosSemidef) (hlt : ‖E_wr n (k + 1) m A‖ < ‖E_wo n (k + 1) m A‖) :
    ¬ WeakVarHolds n (k + 1) d := by
  intro H
  have h1 := H (fun i => V h * A i * (V h).conjTranspose)
    fun i => (hA i).mul_mul_conjTranspose_same _
  have e1 : E_wo n (k + 1) d (fun i => V h * A i * (V h).conjTranspose) =
      V h * E_wo n (k + 1) m A * (V h).conjTranspose := by
    simp only [E_wo, wordProd_V_conj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  have e2 : E_wr n (k + 1) d (fun i => V h * A i * (V h).conjTranspose) =
      V h * E_wr n (k + 1) m A * (V h).conjTranspose := by
    simp only [E_wr, wordProd_V_conj, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [e1, e2, norm_V_conj hm, norm_V_conj hm] at h1
  exact absurd h1 (not_le.mpr hlt)

end Embedding

/-- The second Recht–Ré inequality fails for `k = n = 7` in every dimension `d ≥ 7`. -/
theorem weakVar77_counterexample (d : ℕ) (hd : 7 ≤ d) : ¬ WeakVarHolds 7 7 d :=
  not_holds_of_le (by norm_num) hd B B_posSemidef B_strict

theorem target_proof : TargetProp := weakVar77_counterexample

end AutoMath.WeakVar77
