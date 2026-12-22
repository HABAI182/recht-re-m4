module

public import AutoMath.WeakVarK2.Statement

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Failure of the second Recht–Ré inequality for `k = 2` and every `n ≥ 52`

Write `n = m + 2` and work on `ℝ ⊕ ℝ ^ m`, with `φ` the first unit vector and `𝟙` the all-ones
vector of `ℝ ^ m`. The matrices are

* `φ φᵀ + τ v_b v_bᵀ` for `b < m`, where `v_b = e_b + (2 / m) 𝟙` and
  `τ ^ 2 = 1001 m (m + 2) / (4500 (m + 8))`;
* `w wᵀ` for the two vectors `w = √(1 - q) φ ± √(q / m) 𝟙`, where `q = 1 / 2000`.

All sums that occur have the form `a φ φᵀ + b I + c J`, where `I` and `J` are the identity and the
all-ones matrix of `ℝ ^ m`. The sum over all pairs has norm at most its `φ`-entry `T`, and the
entry of the sum of the fourth powers is less than `T / n`. The second fact makes the `φ`-entry of
the average over distinct pairs larger than `T / n ^ 2`.

A coordinate isometry carries the example to every dimension `d ≥ n - 1`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace AutoMath.WeakVarK2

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

/-- The sum over all pairs. -/
theorem sum_wordProd_two (A : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    ∑ t : Fin 2 → Fin n, wordProd A t = ∑ j, A j * (∑ i, A i * A i) * A j := by
  rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [wordProd_two, Matrix.mul_assoc]

theorem eq_of_mem_filter_not {t : Fin 2 → Fin n}
    (ht : t ∈ Finset.univ.filter fun t : Fin 2 → Fin n => ¬ Function.Injective t) :
    t 1 = t 0 := by
  by_contra hne
  refine (Finset.mem_filter.mp ht).2 fun i j hij => ?_
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- The sum over pairs of distinct indices omits the fourth powers. -/
theorem sum_injective_two (A : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    ∑ t : Fin 2 → Fin n with Function.Injective t, wordProd A t =
      ∑ j, A j * (∑ i, A i * A i) * A j - ∑ j, A j * (A j * A j) * A j := by
  rw [← sum_wordProd_two, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun t : Fin 2 → Fin n => Function.Injective t), add_sub_assoc, left_eq_add, sub_eq_zero]
  refine Finset.sum_nbij' (fun t => t 0) (fun j _ => j) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp only [Finset.mem_univ, Finset.mem_filter, true_and, forall_const]
    exact fun j h => absurd (@h 0 1 rfl) (by decide)
  · intro t ht
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    rw [Subsingleton.elim i 0]
    exact (eq_of_mem_filter_not ht).symm
  · simp
  · intro t ht
    simp only [wordProd_two, eq_of_mem_filter_not ht, Matrix.mul_assoc]

end Words

/-! ### Matrices of the form `a φ φᵀ + b I + c J` -/

section Frame

variable {m : ℕ}

/-- The matrix `a φ φᵀ + b I + c J` on `ℝ ⊕ ℝ ^ m`. -/
def F (m : ℕ) (a b c : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons a fun _ => 0)
    fun i => Fin.cons 0 fun j => (if i = j then b else 0) + c)

theorem F_add (a b c a' b' c' : ℝ) : F m a b c + F m a' b' c' = F m (a + a') (b + b') (c + c') := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [F]
  · simp [F]
  · simp [F]
  · by_cases h : i = j
    · simp [F, h]
      ring
    · simp [F, h]

theorem F_smul (r a b c : ℝ) : r • F m a b c = F m (r * a) (r * b) (r * c) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [F]
  · simp [F]
  · simp [F]
  · by_cases h : i = j <;> simp [F, h, mul_add]

theorem F_mulVec_zero (a b c : ℝ) (x : Fin (m + 1) → ℝ) : (F m a b c).mulVec x 0 = a * x 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, F]

theorem F_mulVec_succ (a b c : ℝ) (x : Fin (m + 1) → ℝ) (i : Fin m) :
    (F m a b c).mulVec x i.succ = b * x i.succ + c * ∑ j : Fin m, x j.succ := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, F, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]

/-- If `b`, `c` are nonnegative and `b + m c ≤ a`, then the norm is at most `a`. This uses
`(∑ x i) ^ 2 ≤ m * ∑ x i ^ 2`. -/
theorem norm_F_le {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b + m * c ≤ a) : ‖F m a b c‖ ≤ a := by
  have ha : 0 ≤ a := le_trans (by positivity) h
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ ha fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (n := m)]
  simp only [F_mulVec_zero, F_mulVec_succ]
  set S := ∑ j : Fin m, x.ofLp j.succ with hS
  set N := ∑ j : Fin m, x.ofLp j.succ ^ 2 with hN
  have hSN : S ^ 2 ≤ m * N := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
      fun j : Fin m => x.ofLp j.succ
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : ∑ i : Fin m, (b * x.ofLp i.succ + c * S) ^ 2 =
      b ^ 2 * N + (2 * b * c + m * c ^ 2) * S ^ 2 := by
    have h1 : ∀ i : Fin m, (b * x.ofLp i.succ + c * S) ^ 2 =
        b ^ 2 * x.ofLp i.succ ^ 2 + 2 * b * c * S * x.ofLp i.succ + c ^ 2 * S ^ 2 :=
      fun i => by ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← hS, ← hN, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [e]
  have h2 : (2 * b * c + m * c ^ 2) * S ^ 2 ≤ (2 * b * c + m * c ^ 2) * (m * N) := by gcongr
  have h3 : (b + m * c) ^ 2 * N ≤ a ^ 2 * N := by gcongr
  nlinarith [h2, h3]

/-- A diagonal entry is at most the norm. -/
theorem entry_le_norm (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : X 0 0 ≤ ‖X‖ := by
  have h1 := real_inner_le_norm (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))
    (Matrix.toEuclideanCLM (𝕜 := ℝ) X (EuclideanSpace.single 0 1))
  have h2 := (Matrix.toEuclideanCLM (𝕜 := ℝ) X).le_opNorm (EuclideanSpace.single 0 1)
  rw [Matrix.inner_toEuclideanCLM] at h1
  rw [Matrix.l2_opNorm_toEuclideanCLM] at h2
  simp only [PiLp.norm_single, norm_one, one_mul, mul_one, PiLp.ofLp_single,
    Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply] at h1 h2
  exact h1.trans h2

/-- Conjugation by rank-one matrices. -/
theorem vecMulVec_mul_mul {ι : Type*} [Fintype ι] (u v : ι → ℝ) (X : Matrix ι ι ℝ) :
    Matrix.vecMulVec u u * X * Matrix.vecMulVec v v =
      (u ⬝ᵥ X.mulVec v) • Matrix.vecMulVec u v := by
  rw [Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, ← Matrix.dotProduct_mulVec,
    Matrix.vecMulVec_smul]

end Frame

/-! ### The matrices of the example -/

section Family

variable {m : ℕ}

/-- The first unit vector. -/
def φ (m : ℕ) : Fin (m + 1) → ℝ := Fin.cons 1 fun _ => 0

/-- The vector `e_b + (2 / m) 𝟙` of `ℝ ^ m`. -/
noncomputable def v (b : Fin m) : Fin (m + 1) → ℝ :=
  Fin.cons 0 fun i => (if i = b then 1 else 0) + 2 / (m : ℝ)

/-- The vector `p φ + r 𝟙`. -/
def w (m : ℕ) (p r : ℝ) : Fin (m + 1) → ℝ := Fin.cons p fun _ => r

/-- The matrix `φ φᵀ + s v_b v_bᵀ`. -/
noncomputable def C (s : ℝ) (b : Fin m) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.vecMulVec (φ m) (φ m) + s • Matrix.vecMulVec (v b) (v b)

/-- The matrix `w wᵀ` for `w = p φ + r 𝟙`. -/
def W (m : ℕ) (p r : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.vecMulVec (w m p r) (w m p r)

/-- The `m + 2` matrices of the example. -/
noncomputable def A (m : ℕ) (s p r : ℝ) : Fin (m + 2) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Fin.cons (W m p r) (Fin.cons (W m p (-r)) (C s))

theorem sum_A (s p r : ℝ) (f : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ →
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    ∑ j, f (A m s p r j) = f (W m p r) + f (W m p (-r)) + ∑ b, f (C s b) := by
  simp only [A, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc]

theorem vecMulVec_posSemidef (u : Fin (m + 1) → ℝ) : (Matrix.vecMulVec u u).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star u

theorem A_posSemidef {s : ℝ} (hs : 0 ≤ s) (p r : ℝ) (j : Fin (m + 2)) :
    (A m s p r j).PosSemidef := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun b => ?_) j) j
  · exact vecMulVec_posSemidef _
  · exact vecMulVec_posSemidef _
  · exact (vecMulVec_posSemidef _).add ((vecMulVec_posSemidef _).smul hs)

theorem φ_dot (x : Fin (m + 1) → ℝ) : φ m ⬝ᵥ x = x 0 := by
  simp [dotProduct, Fin.sum_univ_succ, φ]

theorem v_dot_φ (b : Fin m) : v b ⬝ᵥ φ m = 0 := by
  rw [dotProduct_comm, φ_dot]
  rfl

theorem F_mulVec_φ (a b c : ℝ) : (F m a b c).mulVec (φ m) = a • φ m := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [F_mulVec_zero, φ]
  · simp [F_mulVec_succ, φ]

theorem sum_v (hm : (m : ℝ) ≠ 0) (b : Fin m) : ∑ i : Fin m, v b i.succ = 3 := by
  simp only [v, Fin.cons_succ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  norm_num

theorem sum_v_sq (hm : (m : ℝ) ≠ 0) (b : Fin m) :
    ∑ i : Fin m, v b i.succ * v b i.succ = (m + 8) / m := by
  have h : ∀ i : Fin m, v b i.succ * v b i.succ =
      (if i = b then 1 + 4 / (m : ℝ) else 0) + 4 / (m : ℝ) ^ 2 := by
    intro i
    by_cases hi : i = b <;> simp [v, hi] <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- `v_bᵀ (a φ φᵀ + b I + c J) v_b`. -/
theorem v_quad (hm : (m : ℝ) ≠ 0) (a b c : ℝ) (j : Fin m) :
    v j ⬝ᵥ (F m a b c).mulVec (v j) = b * ((m + 8) / m) + 9 * c := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [F_mulVec_succ, sum_v hm, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, sum_v hm, ← sum_v_sq hm j, Finset.mul_sum]
  simp only [v, Fin.cons_zero, zero_mul, zero_add]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

/-- `wᵀ (a φ φᵀ + b I + c J) w`. -/
theorem w_quad (a b c p r : ℝ) :
    w m p r ⬝ᵥ (F m a b c).mulVec (w m p r) = p ^ 2 * a + r ^ 2 * (m * b + m ^ 2 * c) := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [F_mulVec_zero, F_mulVec_succ, w, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem φφ_eq : Matrix.vecMulVec (φ m) (φ m) = F m 1 0 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [F, φ, Matrix.vecMulVec_apply]

theorem sum_vv (hm : (m : ℝ) ≠ 0) :
    ∑ b : Fin m, Matrix.vecMulVec (v b) (v b) = F m 0 1 (8 / m) := by
  ext i j
  rw [Matrix.sum_apply]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [F, v, Matrix.vecMulVec_apply]
  · simp [F, v, Matrix.vecMulVec_apply]
  · simp [F, v, Matrix.vecMulVec_apply]
  · simp only [Matrix.vecMulVec_apply, v, Fin.cons_succ, F, Matrix.of_apply, mul_add, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

theorem WW_eq (p r : ℝ) : W m p r + W m p (-r) = F m (2 * p ^ 2) 0 (2 * r ^ 2) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp only [F, W, w, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.of_apply, Fin.cons_zero,
      Fin.cons_succ, ite_self] <;> ring

/-- Conjugation of `a φ φᵀ + b I + c J` by `φ φᵀ + s v_b v_bᵀ`. -/
theorem C_conj (hm : (m : ℝ) ≠ 0) (s a b c : ℝ) (j : Fin m) :
    C s j * F m a b c * C s j = a • Matrix.vecMulVec (φ m) (φ m) +
      (s ^ 2 * (b * ((m + 8) / m) + 9 * c)) • Matrix.vecMulVec (v j) (v j) := by
  have h1 : φ m ⬝ᵥ (F m a b c).mulVec (v j) = 0 := by
    rw [φ_dot, F_mulVec_zero]
    simp [v]
  have h2 : v j ⬝ᵥ (F m a b c).mulVec (φ m) = 0 := by
    rw [F_mulVec_φ, dotProduct_smul, v_dot_φ, smul_zero]
  have h3 : φ m ⬝ᵥ (F m a b c).mulVec (φ m) = a := by
    rw [φ_dot, F_mulVec_zero]
    simp [φ]
  simp only [C, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    vecMulVec_mul_mul, h1, h2, h3, v_quad hm, zero_smul, smul_zero, add_zero, zero_add, smul_smul]
  congr 2
  ring

theorem W_conj (a b c p r : ℝ) : W m p r * F m a b c * W m p r =
    (p ^ 2 * a + r ^ 2 * (m * b + m ^ 2 * c)) • W m p r := by
  rw [W, vecMulVec_mul_mul, w_quad]

/-- One step: the sum of the conjugates of `a φ φᵀ + b I + c J` by the `m + 2` matrices. -/
theorem sum_conj (hm : (m : ℝ) ≠ 0) (s p r a b c : ℝ) :
    ∑ j, A m s p r j * F m a b c * A m s p r j =
      F m (m * a + 2 * p ^ 2 * (p ^ 2 * a + r ^ 2 * (m * b + m ^ 2 * c)))
        (s ^ 2 * (b * ((m + 8) / m) + 9 * c))
        (8 / m * (s ^ 2 * (b * ((m + 8) / m) + 9 * c)) +
          2 * r ^ 2 * (p ^ 2 * a + r ^ 2 * (m * b + m ^ 2 * c))) := by
  rw [sum_A s p r fun X => X * F m a b c * X]
  simp only [W_conj, C_conj hm, neg_sq]
  rw [← smul_add, WW_eq, Finset.sum_add_distrib, ← Finset.smul_sum (r := s ^ 2 * _), sum_vv hm,
    Finset.sum_const, φφ_eq, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    F_smul, F_smul, F_smul, F_smul, F_add, F_add]
  congr 1 <;> ring

theorem F_one : F m 1 1 0 = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [F]
  · simp [F, (Fin.succ_ne_zero _).symm]
  · simp [F]
  · simp [F, Matrix.one_apply]

/-- The `φ`-entry of the sum of the fourth powers. -/
theorem sum_fourth (s p r : ℝ) (hw : p ^ 2 + m * r ^ 2 = 1) :
    (∑ j, A m s p r j * (A m s p r j * A m s p r j) * A m s p r j) 0 0 = m + 2 * p ^ 2 := by
  have hW : ∀ r, p ^ 2 + m * r ^ 2 = 1 → W m p r * (W m p r * W m p r) * W m p r = W m p r := by
    intro r h
    have h1 : W m p r * W m p r = W m p r := by
      have h2 := W_conj (m := m) 1 1 0 p r
      rw [F_one, Matrix.mul_one] at h2
      rw [h2, show p ^ 2 * 1 + r ^ 2 * (m * 1 + m ^ 2 * 0) = 1 by linarith, one_smul]
    rw [h1, h1, h1]
  have hC : ∀ b : Fin m, (C s b * (C s b * C s b) * C s b) 0 0 = 1 := by
    intro b
    have h1 : (C s b).mulVec (φ m) = φ m := by
      rw [C, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
        Matrix.vecMulVec_mulVec, v_dot_φ, φ_dot]
      simp [φ]
    have h2 : ∀ X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, X 0 0 = φ m ⬝ᵥ X.mulVec (φ m) := by
      intro X
      rw [φ_dot]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, φ]
    refine (h2 _).trans ?_
    simp only [← Matrix.mulVec_mulVec, h1]
    simp [φ, dotProduct, Fin.sum_univ_succ]
  rw [sum_A s p r fun X => X * (X * X) * X, hW r hw, hW (-r) (by rwa [neg_sq]), Matrix.add_apply,
    Matrix.add_apply, Matrix.sum_apply]
  simp only [hC]
  simp [W, w, Matrix.vecMulVec_apply]
  ring

end Family

/-! ### The comparison -/

section Comparison

/-- The two inequalities between rational functions, where `B` is the coefficient of `I` in the sum
of the squares and `ω` is the factor `wᵀ (∑ A i ^ 2) w`. -/
theorem real_ineq {x B ω : ℝ} (hx : 50 ≤ x) (hB : B = 1001 * (x + 2) / 4500)
    (hω : ω = 1999 / 2000 * (x + 1999 / 1000) + (9 * B + 1 / 1000) / 2000) :
    (x + 2) * (x + 1999 / 1000) < x * (x + 1999 / 1000) + 1999 / 1000 * ω ∧
      9 * (B * (B * (x + 80) + 9 / 1000) / (x + 8)) + 1 / 1000 * ω ≤
        x * (x + 1999 / 1000) + 1999 / 1000 * ω := by
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ x = 50 + t := ⟨x - 50, by linarith, by ring⟩
  subst hω hB
  constructor
  · nlinarith
  · rw [← sub_nonneg]
    have h : (0 : ℝ) < 50 + t + 8 := by positivity
    have e : (50 + t) * (50 + t + 1999 / 1000) + 1999 / 1000 * (1999 / 2000 *
        (50 + t + 1999 / 1000) + (9 * (1001 * (50 + t + 2) / 4500) + 1 / 1000) / 2000) -
        (9 * (1001 * (50 + t + 2) / 4500 * (1001 * (50 + t + 2) / 4500 * (50 + t + 80) + 9 / 1000) /
          (50 + t + 8)) + 1 / 1000 * (1999 / 2000 * (50 + t + 1999 / 1000) +
          (9 * (1001 * (50 + t + 2) / 4500) + 1 / 1000) / 2000)) =
        (1247999 / 2250000 * t ^ 3 + 28894948499 / 500000000 * t ^ 2 +
          2266000327667 / 1500000000 * t + 632935668167 / 2250000000) / (50 + t + 8) := by
      field_simp
      ring
    rw [e]
    positivity

/-- Every `m ≥ 50` gives `m + 2` matrices of size `m + 1` for which the inequality fails. -/
theorem exists_strict (m : ℕ) (hm : 50 ≤ m) :
    ∃ A : Fin (m + 2) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, (∀ i, (A i).PosSemidef) ∧
      ‖E_wr (m + 2) 2 (m + 1) A‖ < ‖E_wo (m + 2) 2 (m + 1) A‖ := by
  have hx : (50 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : (0 : ℝ) < m := by linarith
  set x : ℝ := (m : ℝ) with hxdef
  set s : ℝ := √(1001 * x * (x + 2) / (4500 * (x + 8))) with hs
  set p : ℝ := √(1999 / 2000) with hp
  set r : ℝ := √(1 / (2000 * x)) with hr
  have hs2 : s ^ 2 = 1001 * x * (x + 2) / (4500 * (x + 8)) := Real.sq_sqrt (by positivity)
  have hp2 : p ^ 2 = 1999 / 2000 := Real.sq_sqrt (by norm_num)
  have hr2 : r ^ 2 = 1 / (2000 * x) := Real.sq_sqrt (by positivity)
  refine ⟨A m s p r, A_posSemidef (Real.sqrt_nonneg _) p r, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1001 * (x + 2) / 4500 := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ,
      ω = 1999 / 2000 * (x + 1999 / 1000) + (9 * B + 1 / 1000) / 2000 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = x * (x + 1999 / 1000) + 1999 / 1000 * ω := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = B * (B * (x + 80) + 9 / 1000) / (x + 8) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hω0 : 0 ≤ ω := by rw [hω]; positivity
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  obtain ⟨h1, h2⟩ := real_ineq hx hB hω
  rw [← hT] at h1 h2
  rw [← hα] at h2
  have hsq : ∑ j, A m s p r j * A m s p r j =
      F m (x + 1999 / 1000) B ((8 * B + 1 / 1000) / x) := by
    have h := sum_conj (m := m) hx0.ne' s p r 1 1 0
    simp only [F_one, Matrix.mul_one] at h
    rw [h, ← hxdef, hs2, hp2, hr2, hB]
    congr 1 <;> field_simp <;> ring
  have hsum : ∑ j, A m s p r j * (∑ i, A m s p r i * A m s p r i) * A m s p r j =
      F m T α ((8 * α + ω / 1000) / x) := by
    rw [hsq, sum_conj hx0.ne', ← hxdef, hs2, hp2, hr2, hT, hα, hω, hB]
    congr 1 <;> field_simp <;> ring
  have hwr : ‖E_wr (m + 2) 2 (m + 1) (A m s p r)‖ ≤ ((x + 2) ^ 2)⁻¹ * T := by
    rw [E_wr, sum_wordProd_two, hsum, norm_smul, Real.norm_of_nonneg (by positivity)]
    push_cast
    gcongr
    refine norm_F_le hα0 (by positivity) ?_
    rw [← hxdef, mul_div_cancel₀ _ hx0.ne']
    linarith
  have hwo : ((x + 2) * (x + 1))⁻¹ * (T - (x + 1999 / 1000)) ≤
      ‖E_wo (m + 2) 2 (m + 1) (A m s p r)‖ := by
    refine le_trans (le_of_eq ?_) (entry_le_norm _)
    have hw : p ^ 2 + (m : ℝ) * r ^ 2 = 1 := by
      rw [← hxdef, hp2, hr2]
      field_simp
      norm_num
    rw [E_wo, sum_injective_two, hsum, Matrix.smul_apply, Matrix.sub_apply, sum_fourth s p r hw,
      hp2, ← hxdef]
    simp only [Nat.descFactorial, F, Matrix.of_apply, Fin.cons_zero, smul_eq_mul]
    push_cast
    rw [← hxdef]
    congr 1
    · congr 1
      norm_num
      ring
    · ring
  refine lt_of_le_of_lt hwr (lt_of_lt_of_le ?_ hwo)
  rw [inv_mul_lt_iff₀ (by positivity), ← mul_assoc, ← div_eq_mul_inv, div_mul_eq_mul_div,
    lt_div_iff₀ (by positivity)]
  nlinarith

end Comparison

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

/-- The second Recht–Ré inequality fails for `k = 2`, every `n ≥ 52` and every `d ≥ n - 1`. -/
theorem weakVarK2_counterexample (n d : ℕ) (hn : 52 ≤ n) (hd : n - 1 ≤ d) :
    ¬ WeakVarHolds n 2 d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨A, hA, hlt⟩ := exists_strict m (by omega)
  exact not_holds_of_le (Nat.succ_pos m) (by omega) A hA hlt

theorem target_proof : TargetProp := weakVarK2_counterexample

end AutoMath.WeakVarK2
