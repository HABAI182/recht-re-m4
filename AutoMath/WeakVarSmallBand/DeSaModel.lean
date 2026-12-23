module

public import AutoMath.WeakVarSmallBand.Words

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Matrices built from a regular simplex

In `ℝ ^ n` let `u = n ^ (-1/2) 𝟙` and let `z_1, …, z_n` be the unit vectors along
`e_j - 𝟙 / n`. They are orthogonal to `u`, their sum is zero, and `⟨z_i, z_j⟩ = -ρ` for `i ≠ j`,
where `ρ = 1 / (n - 1)`. The matrices of the example are the positive square roots
`I - u uᵀ - z_j z_jᵀ + (1 / √2) (u + z_j) (u + z_j)ᵀ` of `I + u z_jᵀ + z_j uᵀ`.

The average of their squares is the identity, and `‖A_{t (k-1)} ⋯ A_{t 0} u‖²` has the same value
`(state ρ k).2.2` for all injective `t`. So the inequality fails if this value exceeds `1`.
-/

@[expose] public section

open Matrix Finset

namespace AutoMath.WeakVarSmallBand

open AutoMath.WeakVarK2 (WeakVarHolds)

/-- The recursion for the triple `(α, C, N)`: after some distinct letters `x` is the image of `u`,
`α = ⟨u, x⟩`, `-ρ C = ⟨z_j, x⟩` for the unused `j`, and `N = ‖x‖²`. -/
noncomputable def state (ρ : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1, 0, 1)
  | k + 1 =>
    let s := state ρ k
    let a := (s.1 - ρ * s.2.1) / √2
    (a, s.2.1 + a + ρ * s.2.1, s.2.2 - 2 * ρ * s.1 * s.2.1)

section Model

variable {n : ℕ}

/-- The unit vector along `𝟙`. -/
noncomputable def u (n : ℕ) : Fin n → ℝ := fun _ => (√n)⁻¹

/-- The unit vector along `e_j - 𝟙 / n`. -/
noncomputable def z (j : Fin n) : Fin n → ℝ := fun i =>
  √(n / (n - 1)) * ((if i = j then 1 else 0) - (n : ℝ)⁻¹)

theorem u_dot_u (hn : 2 ≤ n) : u n ⬝ᵥ u n = 1 := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [dotProduct, u, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n), sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem u_dot_z (hn : 2 ≤ n) (j : Fin n) : u n ⬝ᵥ z j = 0 := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [dotProduct, u, z, ← mul_sum, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  simp

theorem z_dot_z (hn : 2 ≤ n) (i j : Fin n) :
    z i ⬝ᵥ z j = if i = j then 1 else -(1 / ((n : ℝ) - 1)) := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h2 : √(n / ((n : ℝ) - 1)) * √(n / (n - 1)) = n / (n - 1) :=
    Real.mul_self_sqrt (by positivity)
  have h3 : ∀ l, z i l * z j l = n / (n - 1) *
      ((if l = i then (if l = j then 1 else 0) else 0) - (if l = i then (n : ℝ)⁻¹ else 0) -
        (if l = j then (n : ℝ)⁻¹ else 0) + (n : ℝ)⁻¹ * (n : ℝ)⁻¹) := by
    intro l
    rw [← h2]
    simp only [z]
    split_ifs <;> ring
  simp only [dotProduct, h3, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ,
    ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  split_ifs
  · field_simp
    ring
  · field_simp
    ring

theorem sum_z (x : Fin n → ℝ) (hn : 2 ≤ n) : ∑ j : Fin n, (z j ⬝ᵥ x) = 0 := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  simp only [dotProduct, z]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [← sum_mul, ← mul_sum, sum_sub_distrib]
  simp [h0]

/-- The matrices of the example. -/
noncomputable def A (j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  1 - vecMulVec (u n) (u n) - vecMulVec (z j) (z j) + (√2)⁻¹ • vecMulVec (u n + z j) (u n + z j)

theorem A_mulVec (j : Fin n) (x : Fin n → ℝ) :
    A j *ᵥ x = x - (u n ⬝ᵥ x) • u n - (z j ⬝ᵥ x) • z j +
      ((√2)⁻¹ * (u n ⬝ᵥ x + z j ⬝ᵥ x)) • (u n + z j) := by
  simp only [A, add_mulVec, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, add_dotProduct,
    op_smul_eq_smul, smul_smul]

theorem inv_sqrt_two : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem A_posSemidef (hn : 2 ≤ n) (j : Fin n) : (A j).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · simp [Matrix.IsHermitian, A, transpose_vecMulVec, conjTranspose_eq_transpose_of_trivial]
  · have h0 : 0 ≤ (x - (u n ⬝ᵥ x) • u n - (z j ⬝ᵥ x) • z j) ⬝ᵥ
        (x - (u n ⬝ᵥ x) • u n - (z j ⬝ᵥ x) • z j) := by
      simpa using dotProduct_star_self_nonneg (x - (u n ⬝ᵥ x) • u n - (z j ⬝ᵥ x) • z j)
    have h1 := z_dot_z hn j j
    rw [ite_eq_left rfl] at h1
    have h2 : 0 ≤ (√2)⁻¹ * (u n ⬝ᵥ x + z j ⬝ᵥ x) ^ 2 := by positivity
    simp only [star_trivial, A_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
      sub_dotProduct, smul_dotProduct, smul_eq_mul, u_dot_u hn, u_dot_z hn, h1,
      dotProduct_comm (z j) (u n), dotProduct_comm x (u n), dotProduct_comm x (z j)] at h0 ⊢
    nlinarith

/-- The norm of an image. -/
theorem A_norm (hn : 2 ≤ n) (j : Fin n) (x : Fin n → ℝ) :
    (A j *ᵥ x) ⬝ᵥ (A j *ᵥ x) = x ⬝ᵥ x + 2 * (u n ⬝ᵥ x) * (z j ⬝ᵥ x) := by
  have h1 := z_dot_z hn j j
  rw [ite_eq_left rfl] at h1
  simp only [A_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, add_dotProduct,
      sub_dotProduct, smul_dotProduct, smul_eq_mul, u_dot_u hn, u_dot_z hn, h1,
      dotProduct_comm (z j) (u n), dotProduct_comm x (u n), dotProduct_comm x (z j)]
  linear_combination (2 * (u n ⬝ᵥ x + z j ⬝ᵥ x) ^ 2) * inv_sqrt_two

/-- The average of the squares is the identity. -/
theorem iid_A (hn : 2 ≤ n) (k : ℕ) (v : Fin n → ℝ) :
    iid (A (n := n)) k v = (n : ℝ) ^ k * (v ⬝ᵥ v) := by
  induction k generalizing v with
  | zero => simp [iid]
  | succ k ih =>
    simp only [iid, ih, A_norm hn, ← mul_sum, sum_add_distrib, sum_z v hn, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring

/-- The image of `u` under distinct letters. -/
theorem run_state (hn : 2 ≤ n) (k : ℕ) (t : Fin k → Fin n) (ht : Function.Injective t) :
    let x := run A k t (u n)
    let s := state (1 / ((n : ℝ) - 1)) k
    u n ⬝ᵥ x = s.1 ∧ (∀ j, (∀ i, t i ≠ j) → z j ⬝ᵥ x = -(1 / ((n : ℝ) - 1)) * s.2.1) ∧
      x ⬝ᵥ x = s.2.2 := by
  induction k with
  | zero =>
    refine ⟨u_dot_u hn, fun j _ => ?_, u_dot_u hn⟩
    simp [run, state, dotProduct_comm (z j), u_dot_z hn]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun i => t i.castSucc) (ht.comp (Fin.castSucc_injective k))
    have h4 := h2 (t (Fin.last k)) fun i h => (Fin.castSucc_lt_last i).ne (ht h)
    have h5 := z_dot_z hn (t (Fin.last k)) (t (Fin.last k))
    rw [ite_eq_left rfl] at h5
    refine ⟨?_, fun j hj => ?_, ?_⟩
    · simp only [run, A_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        u_dot_u hn, u_dot_z hn, h1, h4, state]
      ring
    · have h6 := h2 j fun i => hj i.castSucc
      have h7 := z_dot_z hn j (t (Fin.last k))
      rw [ite_eq_right fun h => hj _ h.symm] at h7
      simp only [run, A_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (z j) (u n), u_dot_z hn, h1, h4, h6, h7, state]
      ring
    · rw [run, A_norm hn, h1, h3, h4, state]
      ring

end Model

/-- If the value for distinct letters exceeds `1`, then the inequality fails. -/
theorem not_holds_of_state {n k d : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hkn : k ≤ n) (hnd : n ≤ d)
    (h : 1 < (state (1 / ((n : ℝ) - 1)) k).2.2) : ¬ WeakVarHolds n k d := by
  refine not_holds_of_labels hk (Fintype.card_fin n) hkn A (A_posSemidef hn)
    (Fin.castLEEmb hnd) one_pos (fun v => by rw [iid_A hn, one_mul]) (u n) ?_
  rw [sum_congr rfl fun t ht => (run_state hn k t (mem_filter.mp ht).2).2.2, sum_const,
    WeakVarK2.card_injective, nsmul_eq_mul, u_dot_u hn]
  have : (0 : ℝ) < n.descFactorial k := by exact_mod_cast Nat.descFactorial_pos.mpr hkn
  nlinarith

end AutoMath.WeakVarSmallBand
