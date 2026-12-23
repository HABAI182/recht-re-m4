module

public import AutoMath.WeakVarAllK.Lemma1
public import AutoMath.WeakVarAllK.Urn

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The two-sign family in dimension three

On `ℝ ^ 2` take `B b = h w_b w_bᵀ` with `w_b = (3 / 8, σ_b)`, where the `M` signs `σ_b` alternate.
Then `⟨w_b, w_c⟩ = y + σ_b σ_c` with `y = 9 / 64`, and
`(y + σ_b σ_c)² = (1 + y²) (1 + κ σ_b σ_c)` with `κ = 1152 / 4177`. So the averages over distinct
letters are averages of `pth`, and the averages over all words obey a recursion for two numbers.
-/

@[expose] public section

open Matrix Finset

namespace AutoMath.WeakVarAllK

open AutoMath.WeakVarK2 (WeakVarHolds)
open AutoMath.WeakVarSmallBand (iid)

variable {M : ℕ}

/-- Alternating signs. -/
def sg (b : Fin M) : ℝ := (-1) ^ (b : ℕ)

theorem sg_cases (b : Fin M) : sg b = 1 ∨ sg b = -1 := neg_one_pow_eq_or ℝ _

/-- The sum of the signs. -/
theorem sum_sg : ∑ b : Fin M, sg b = if Even M then 0 else 1 := by
  rw [← neg_one_geom_sum, ← Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i) M]
  rfl

theorem sum_sg_cases : ∑ b : Fin M, sg b = 0 ∨ ∑ b : Fin M, sg b = 1 := by
  rw [sum_sg]
  split_ifs <;> simp

/-- The vector `(3 / 8, s)`. -/
noncomputable def wv (s : ℝ) : Fin 2 → ℝ := ![3 / 8, s]

/-- The unit vector `v₀`. -/
def e₀ : Fin 2 → ℝ := ![1, 0]

/-- The matrices of the family. -/
noncomputable def Bs (h : ℝ) (b : Fin M) : Matrix (Fin 2) (Fin 2) ℝ :=
  h • vecMulVec (wv (sg b)) (wv (sg b))

theorem wv_dot (s t : ℝ) : wv s ⬝ᵥ wv t = 9 / 64 + s * t := by
  simp only [dotProduct, wv, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

theorem wv_e₀ (s : ℝ) : wv s ⬝ᵥ e₀ = 3 / 8 := by simp [dotProduct, wv, e₀]

theorem Bs_mulVec (h : ℝ) (b : Fin M) (v : Fin 2 → ℝ) :
    Bs h b *ᵥ v = (h * (wv (sg b) ⬝ᵥ v)) • wv (sg b) := by
  rw [Bs, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]

theorem Bs_posSemidef {h : ℝ} (hh : 0 ≤ h) (b : Fin M) : (Bs h b).PosSemidef := by
  refine PosSemidef.smul ?_ hh
  simpa using posSemidef_vecMulVec_self_star (wv (sg b))

/-! ### Distinct letters -/

theorem seqRun_Bs (h : ℝ) (w : ℕ → Fin M) (r : ℕ) :
    seqRun (Bs h) w e₀ (r + 1) = (h ^ (r + 1) * (3 / 8) * pth sg (9 / 64) 1 r w) •
      wv (sg (w r)) := by
  induction r with
  | zero => rw [seqRun, seqRun, Bs_mulVec, wv_e₀, pth, prod_range_zero, mul_one, zero_add, pow_one]
  | succ r ih =>
    rw [seqRun, ih, Bs_mulVec, dotProduct_smul, wv_dot, smul_eq_mul, pth_succ]
    congr 1
    ring

theorem dot_seqRun (h : ℝ) (w : ℕ → Fin M) (r : ℕ) :
    e₀ ⬝ᵥ seqRun (Bs h) w e₀ (r + 1) = h ^ (r + 1) * (9 / 64) * pth sg (9 / 64) 1 r w := by
  rw [seqRun_Bs, dotProduct_smul, dotProduct_comm, wv_e₀, smul_eq_mul]
  ring

theorem pth_sq (w : ℕ → Fin M) (r : ℕ) :
    pth sg (9 / 64) 1 r w ^ 2 = (4177 / 4096) ^ r * pth sg 1 (1152 / 4177) r w := by
  induction r with
  | zero => simp [pth]
  | succ r ih =>
    rw [pth_succ, pth_succ, mul_pow, ih, pow_succ]
    rcases sign_mul sg_cases (w r) (w (r + 1)) with h | h <;> rw [h] <;> ring

theorem norm_seqRun (h : ℝ) (w : ℕ → Fin M) (r : ℕ) :
    seqRun (Bs h) w e₀ (r + 1) ⬝ᵥ seqRun (Bs h) w e₀ (r + 1) =
      657 / 4096 * (h ^ 2) ^ (r + 1) * (4177 / 4096) ^ r * pth sg 1 (1152 / 4177) r w := by
  rw [seqRun_Bs, smul_dotProduct, dotProduct_smul, wv_dot, sign_mul_self sg_cases, smul_eq_mul,
    smul_eq_mul]
  have := pth_sq w r
  linear_combination (657 / 4096 * (h ^ 2) ^ (r + 1)) * this

/-! ### All words -/

theorem iid_smul {β ι : Type*} [Fintype β] [Fintype ι] (B : β → Matrix ι ι ℝ) (k : ℕ) (c : ℝ)
    (x : ι → ℝ) : iid B k (c • x) = c ^ 2 * iid B k x := by
  induction k generalizing x with
  | zero =>
    simp only [iid, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  | succ k ih => simp only [iid, mulVec_smul, ih, ← mul_sum]

/-- A sum over the labels of a function of the sign. -/
theorem sum_sign (f : ℝ → ℝ) : ∑ b : Fin M, f (sg b) =
    (M + ∑ b : Fin M, sg b) / 2 * f 1 + (M - ∑ b : Fin M, sg b) / 2 * f (-1) := by
  have h : ∀ b : Fin M, f (sg b) = (f 1 + f (-1)) / 2 + sg b * ((f 1 - f (-1)) / 2) := by
    intro b
    rcases sg_cases b with h | h <;> rw [h] <;> ring
  simp only [h, sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The sum over the labels of the form at `w_b`, and the same sum with signs. -/
noncomputable def tT (M : ℕ) (h : ℝ) (j : ℕ) : ℝ := ∑ b : Fin M, iid (Bs (M := M) h) j (wv (sg b))

/-- See `tT`. -/
noncomputable def tE (M : ℕ) (h : ℝ) (j : ℕ) : ℝ :=
  ∑ b : Fin M, sg b * iid (Bs (M := M) h) j (wv (sg b))

theorem iid_succ (h : ℝ) (j : ℕ) (v : Fin 2 → ℝ) : iid (Bs (M := M) h) (j + 1) v =
    h ^ 2 * ((9 / 64 * v 0 ^ 2 + v 1 ^ 2) * tT M h j + 3 / 4 * v 0 * v 1 * tE M h j) := by
  simp only [iid, Bs_mulVec, iid_smul, tT, tE, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  have h1 : wv (sg b) ⬝ᵥ v = 3 / 8 * v 0 + sg b * v 1 := by
    simp [dotProduct, wv, Fin.sum_univ_two]
  rw [h1]
  linear_combination (h ^ 2 * v 1 ^ 2 * iid (Bs h) j (wv (sg b))) * sign_mul_self sg_cases b

theorem iid_wv (h : ℝ) (j : ℕ) (b : Fin M) : iid (Bs (M := M) h) (j + 1) (wv (sg b)) =
    h ^ 2 * (4177 / 4096) * (tT M h j + 1152 / 4177 * sg b * tE M h j) := by
  rw [iid_succ]
  simp only [wv, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (h ^ 2 * tT M h j) * sign_mul_self sg_cases b

theorem tT_succ (h : ℝ) (j : ℕ) : tT M h (j + 1) = h ^ 2 * (4177 / 4096) *
    (M * tT M h j + 1152 / 4177 * (∑ b : Fin M, sg b) * tE M h j) := by
  rw [tT]
  simp only [iid_wv, ← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← sum_mul]

theorem tE_succ (h : ℝ) (j : ℕ) : tE M h (j + 1) = h ^ 2 * (4177 / 4096) *
    ((∑ b : Fin M, sg b) * tT M h j + 1152 / 4177 * M * tE M h j) := by
  rw [tE]
  simp only [iid_wv]
  have : ∀ b : Fin M, sg b * (h ^ 2 * (4177 / 4096) *
      (tT M h j + 1152 / 4177 * sg b * tE M h j)) = h ^ 2 * (4177 / 4096) *
        (sg b * tT M h j + 1152 / 4177 * tE M h j) := fun b => by
    linear_combination (h ^ 2 * (4177 / 4096) * (1152 / 4177) * tE M h j) *
      sign_mul_self sg_cases b
  simp only [this, ← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← sum_mul]
  ring

/-- The bounds for the two sums, where `D ∈ {0, 1}` is the sum of the signs. -/
theorem tT_bound (hM : 0 < M) (h : ℝ) (j : ℕ) :
    0 ≤ tE M h j ∧ tE M h j ≤ 4177 / 3025 * (∑ b : Fin M, sg b) / M * tT M h j ∧
      tT M h j ≤ 73 / 64 * M * (h ^ 2 * (4177 / 4096) * M *
        (1 + 1152 / 3025 * (∑ b : Fin M, sg b) / M ^ 2)) ^ j := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hD : 0 ≤ ∑ b : Fin M, sg b := by rcases sum_sg_cases (M := M) with h | h <;> simp [h]
  have hDD : (∑ b : Fin M, sg b) * (∑ b : Fin M, sg b) = ∑ b : Fin M, sg b := by
    rcases sum_sg_cases (M := M) with h | h <;> simp [h]
  induction j with
  | zero =>
    have h1 : ∀ b : Fin M, wv (sg b) ⬝ᵥ wv (sg b) = 73 / 64 := fun b => by
      rw [wv_dot, sign_mul_self sg_cases]
      norm_num
    have h2 : tT M h 0 = 73 / 64 * M := by
      simp only [tT, iid, h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have h3 : tE M h 0 = 73 / 64 * ∑ b : Fin M, sg b := by
      simp only [tE, iid, h1, ← sum_mul]
      ring
    rw [h2, h3]
    refine ⟨by positivity, ?_, by simp⟩
    rw [show 4177 / 3025 * (∑ b : Fin M, sg b) / M * (73 / 64 * M) =
      4177 / 3025 * (73 / 64 * ∑ b : Fin M, sg b) by field_simp]
    linarith
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hT : 0 ≤ tT M h j := sum_nonneg fun b _ => iid_nonneg _ _ _
    rw [tT_succ, tE_succ]
    generalize (∑ b : Fin M, sg b) = D at *
    generalize tT M h j = T at *
    generalize tE M h j = E at *
    have hg : 0 ≤ h ^ 2 * (4177 / 4096) := by positivity
    generalize h ^ 2 * (4177 / 4096) = g at *
    have h4 : (M : ℝ) * E ≤ 4177 / 3025 * D * T := by
      calc (M : ℝ) * E ≤ M * (4177 / 3025 * D / M * T) := by gcongr
        _ = 4177 / 3025 * D * T := by field_simp
    refine ⟨by positivity, ?_, ?_⟩
    · have h5 : D * T + 1152 / 4177 * M * E ≤ 4177 / 3025 * D * T := by linarith
      calc g * (D * T + 1152 / 4177 * M * E) ≤ g * (4177 / 3025 * D * T) := by gcongr
        _ = 4177 / 3025 * D / M * (g * (M * T)) := by field_simp
        _ ≤ 4177 / 3025 * D / M * (g * (M * T + 1152 / 4177 * D * E)) := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
    · have h6 : D * E ≤ 4177 / 3025 * D / M * T := by
        calc D * E ≤ D * (4177 / 3025 * D / M * T) := by gcongr
          _ = 4177 / 3025 * (D * D) / M * T := by ring
          _ = _ := by rw [hDD]
      have h7 : M * T + 1152 / 4177 * D * E ≤ M * (1 + 1152 / 3025 * D / M ^ 2) * T := by
        have : M * (1 + 1152 / 3025 * D / M ^ 2) * T =
            M * T + 1152 / 4177 * (4177 / 3025 * D / M * T) := by
          field_simp
        rw [this]
        linarith
      calc g * (M * T + 1152 / 4177 * D * E) ≤ g * (M * (1 + 1152 / 3025 * D / M ^ 2) * T) := by
            gcongr
        _ ≤ g * (M * (1 + 1152 / 3025 * D / M ^ 2) *
            (73 / 64 * M * (g * M * (1 + 1152 / 3025 * D / M ^ 2)) ^ j)) := by gcongr
        _ = _ := by ring

/-- The number `(1 + y) (1 + y ((1 + c) D / M)² / (1 - y)) / (1 + y²)` is close to `4672 / 4177`,
and `(1 - 57 / (500 k)) ^ k` is small enough to compensate it. -/
theorem norm_small {k : ℕ} (hk : 0 < k) (hM : 138 ≤ M) (hMk : 300 * k ≤ M ^ 2) {D : ℝ}
    (hD : 0 ≤ D) (hD1 : D ≤ 1) :
    4672 / 4177 * (1 + 1 / 3 * (D / (M : ℝ) ^ 2)) * (1 - 57 / (500 * (k : ℝ))) ^ k *
      (1 + 1152 / 3025 * D / (M : ℝ) ^ 2) ^ k < 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hM' : (138 : ℝ) ≤ M := by exact_mod_cast hM
  have hMk' : 300 * (k : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast hMk
  have hx : 57 / (500 * (k : ℝ)) ≤ 57 / 500 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1 : (1 - 57 / (500 * (k : ℝ))) ^ k ≤ Real.exp (-(57 / 500)) := by
    calc (1 - 57 / (500 * (k : ℝ))) ^ k ≤ Real.exp (-(57 / (500 * k))) ^ k := by
          gcongr
          · linarith
          · linarith [Real.add_one_le_exp (-(57 / (500 * (k : ℝ))))]
      _ = Real.exp (-(57 / 500)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  have h2 : (1 + 1152 / 3025 * D / (M : ℝ) ^ 2) ^ k ≤ Real.exp (1152 / 3025 / 300) := by
    calc (1 + 1152 / 3025 * D / (M : ℝ) ^ 2) ^ k ≤
          Real.exp (1152 / 3025 / (300 * k)) ^ k := by
          gcongr
          refine le_trans ?_ (Real.add_one_le_exp _)
          rw [add_comm]
          gcongr
          linarith
      _ = _ := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  have h3 : (1 : ℝ) + 1 / 3 * (D / (M : ℝ) ^ 2) ≤ 1 + 1 / 3 * (1 / 138 ^ 2) := by gcongr
  have h4 : Real.exp (1152 / 3025 / 300) * Real.exp (-(57 / 500)) =
      (Real.exp (57 / 500 - 1152 / 3025 / 300))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  have h5 : (1.1192 : ℝ) ≤ Real.exp (57 / 500 - 1152 / 3025 / 300) := by
    have := Real.quadratic_le_exp_of_nonneg
      (show (0 : ℝ) ≤ 57 / 500 - 1152 / 3025 / 300 by norm_num)
    have h := Real.sum_le_exp_of_nonneg
      (show (0 : ℝ) ≤ 57 / 500 - 1152 / 3025 / 300 by norm_num) 4
    refine le_trans ?_ h
    norm_num [sum_range_succ, Nat.factorial]
  have h0 : 0 ≤ (1 - 57 / (500 * (k : ℝ))) ^ k := pow_nonneg (by linarith) _
  calc 4672 / 4177 * (1 + 1 / 3 * (D / (M : ℝ) ^ 2)) * (1 - 57 / (500 * (k : ℝ))) ^ k *
      (1 + 1152 / 3025 * D / (M : ℝ) ^ 2) ^ k ≤ 4672 / 4177 * (1 + 1 / 3 * (1 / 138 ^ 2)) *
        Real.exp (-(57 / 500)) * Real.exp (1152 / 3025 / 300) := by gcongr
    _ = 4672 / 4177 * (1 + 1 / 3 * (1 / 138 ^ 2)) *
        (Real.exp (57 / 500 - 1152 / 3025 / 300))⁻¹ := by rw [← h4]; ring
    _ ≤ 4672 / 4177 * (1 + 1 / 3 * (1 / 138 ^ 2)) * (1.1192 : ℝ)⁻¹ := by gcongr
    _ < 1 := by norm_num

/-- The reduction of the second-order criterion to one inequality for averages of `pth`. The
numbers `q r` bound these averages with the factor `h ^ (r + 1)`, where `hl ≤ h ≤ 1`. -/
theorem not_holds_of_gain [NeZero M] {K d : ℕ} (hd : 3 ≤ d) (hM : 138 ≤ M) (hK : K + 1 ≤ M)
    (hMk : 300 * (K + 1) ≤ M ^ 2) {hl : ℝ} (hl0 : 0 ≤ hl)
    (hl1 : hl ^ 2 ≤ (1 - 57 / (500 * ((K : ℝ) + 1))) * (1 + 2 / (M : ℝ)) * (4096 / 4177))
    {q : ℕ → ℝ} (hq : ∀ r < K, avg M (pth (sg (M := M)) (9 / 64) 1 r) ≤ q r ∧
      hl ^ (r + 1) * avg M (pth (sg (M := M)) (9 / 64) 1 r) ≤ q r)
    (hF : 2 * (K : ℝ) + 2 * ∑ r ∈ range K, ((K : ℝ) - 1 - r) *
        (9 / 64 * q r) <
      657 / 4177 * ∑ r ∈ range K, (1 - 57 / (500 * ((K : ℝ) + 1))) ^ (r + 1) *
        (((M : ℝ) - r) * (1 + 2 / (M : ℝ)) ^ (r + 1) *
            avg M (pth (sg (M := M)) 1 (1152 / 4177) r) -
          (M + 1) * (1 + 1152 / 3025 * (∑ b : Fin M, sg b) / (M : ℝ) ^ 2) ^ r)) :
    ¬ WeakVarHolds (M + 2) (K + 1) d := by
  have hM' : (138 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hD : 0 ≤ ∑ b : Fin M, sg b := by rcases sum_sg_cases (M := M) with h | h <;> simp [h]
  have hD1 : ∑ b : Fin M, sg b ≤ 1 := by rcases sum_sg_cases (M := M) with h | h <;> simp [h]
  have hDD : (∑ b : Fin M, sg b) * (∑ b : Fin M, sg b) = ∑ b : Fin M, sg b := by
    rcases sum_sg_cases (M := M) with h | h <;> simp [h]
  have hns := norm_small (M := M) K.succ_pos hM hMk hD hD1
  push_cast at hns
  have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
  have hG0 : 0 < 1 - 57 / (500 * ((K : ℝ) + 1)) := by
    rw [sub_pos, div_lt_one (by positivity)]
    linarith
  have hG1 : 1 - 57 / (500 * ((K : ℝ) + 1)) ≤ 1 := by
    have : 0 ≤ 57 / (500 * ((K : ℝ) + 1)) := by positivity
    linarith
  generalize 1 - 57 / (500 * ((K : ℝ) + 1)) = G at *
  -- The scale `h`.
  obtain ⟨h, hh0, hh⟩ : ∃ h : ℝ, 0 ≤ h ∧ h ^ 2 = G * (1 + 2 / M) * (4096 / 4177) :=
    ⟨√(G * (1 + 2 / M) * (4096 / 4177)), Real.sqrt_nonneg _, Real.sq_sqrt (by positivity)⟩
  have hh1 : h ≤ 1 := by
    refine (sq_le_one_iff₀ hh0).mp ?_
    rw [hh]
    have h1 : 2 / (M : ℝ) ≤ 2 / 138 := by gcongr
    calc G * (1 + 2 / M) * (4096 / 4177) ≤ 1 * (1 + 2 / 138) * (4096 / 4177) := by gcongr
      _ ≤ 1 := by norm_num
  have hhM : h ^ 2 * (4177 / 4096) * M = G * (M + 2) := by
    rw [hh]
    field_simp
  have hT := fun j => tT_bound (M := M) (by omega) h j
  simp only [hhM] at hT
  set D := ∑ b : Fin M, sg b with hDdef
  set V : ℝ := 1 + 1152 / 3025 * D / (M : ℝ) ^ 2 with hV
  have hV0 : 1 ≤ V := le_add_of_nonneg_right (by positivity)
  let J : Option (Fin 2) ↪ Fin d :=
    (finSuccEquiv 2).symm.toEmbedding.trans (Fin.castLEEmb hd)
  refine not_holds_of_second_order (Bs (M := M) h) e₀ (μ := 4672 / 4177 *
    (1 + 1 / 3 * (D / (M : ℝ) ^ 2)) * G ^ (K + 1) * V ^ (K + 1)) (Fintype.card_fin M) rfl
    K.succ_pos hK (Bs_posSemidef hh0) (by simp [dotProduct, e₀]) J hns ?_ ?_
  · intro x
    obtain ⟨h1, h2, h3⟩ := hT K
    have hT0 : 0 ≤ tT M h K := sum_nonneg fun b _ => iid_nonneg _ _ _
    rw [iid_succ]
    have hdot : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two]
      ring
    have h4 : 3 / 4 * x 0 * x 1 * tE M h K ≤ (55 / 64 * x 0 ^ 2 +
        1 / 3 * (D / (M : ℝ) ^ 2) * x 1 ^ 2) * tT M h K := by
      have h5 : |x 0 * x 1| * tE M h K ≤ |x 0 * x 1| * (4177 / 3025 * D / M * tT M h K) := by
        gcongr
      have h6 : x 0 * x 1 * tE M h K ≤ |x 0 * x 1| * tE M h K := by
        gcongr
        exact le_abs_self _
      have h7 : 3 / 4 * (|x 0 * x 1| * (4177 / 3025 * D / M)) ≤ 55 / 64 * x 0 ^ 2 +
          1 / 3 * (D / (M : ℝ) ^ 2) * x 1 ^ 2 := by
        have h8 : D / (M : ℝ) ^ 2 = (D / M) ^ 2 := by rw [div_pow, pow_two D, hDD]
        rw [h8, abs_mul, ← sq_abs (x 0), ← sq_abs (x 1)]
        have : 4177 / 3025 * D / (M : ℝ) = 4177 / 3025 * (D / M) := by ring
        rw [this]
        nlinarith [sq_nonneg (55 / 64 * |x 0| - 3 / 8 * (4177 / 3025) * (|x 1| * (D / M))),
          sq_nonneg (|x 1| * (D / M))]
      calc 3 / 4 * x 0 * x 1 * tE M h K = 3 / 4 * (x 0 * x 1 * tE M h K) := by ring
        _ ≤ 3 / 4 * (|x 0 * x 1| * (4177 / 3025 * D / M * tT M h K)) := by linarith
        _ = 3 / 4 * (|x 0 * x 1| * (4177 / 3025 * D / M)) * tT M h K := by ring
        _ ≤ _ := by gcongr
    have hw : (0 : ℝ) ≤ 1 / 3 * (D / (M : ℝ) ^ 2) := by positivity
    calc h ^ 2 * ((9 / 64 * x 0 ^ 2 + x 1 ^ 2) * tT M h K + 3 / 4 * x 0 * x 1 * tE M h K) ≤
          h ^ 2 * ((1 + 1 / 3 * (D / (M : ℝ) ^ 2)) * (x 0 ^ 2 + x 1 ^ 2) * tT M h K) := by
          gcongr
          nlinarith [mul_nonneg (mul_nonneg hw (sq_nonneg (x 0))) hT0]
      _ ≤ h ^ 2 * ((1 + 1 / 3 * (D / (M : ℝ) ^ 2)) * (x 0 ^ 2 + x 1 ^ 2) *
          (73 / 64 * M * (G * (M + 2) * V) ^ K)) := by gcongr
      _ = 4672 / 4177 * (1 + 1 / 3 * (D / (M : ℝ) ^ 2)) * (h ^ 2 * (4177 / 4096) * M) *
          (G * (M + 2) * V) ^ K * (x 0 ^ 2 + x 1 ^ 2) := by ring
      _ = 4672 / 4177 * (1 + 1 / 3 * (D / (M : ℝ) ^ 2)) * (G * (M + 2)) *
          (G * (M + 2) * V) ^ K * (x 0 ^ 2 + x 1 ^ 2) * 1 := by rw [hhM, mul_one]
      _ ≤ 4672 / 4177 * (1 + 1 / 3 * (D / (M : ℝ) ^ 2)) * (G * (M + 2)) *
          (G * (M + 2) * V) ^ K * (x 0 ^ 2 + x 1 ^ 2) * V := by gcongr
      _ = _ := by
          rw [hdot, mul_pow, mul_pow]
          push_cast
          ring
  · have hlh : hl ≤ h := (sq_le_sq₀ hl0 hh0).mp (by rwa [hh])
    have hn : ((M + 2 : ℕ) : ℝ) = M + 2 := by push_cast; ring
    -- The first moments.
    have h1 : ∀ r < K, avg M (fun w => e₀ ⬝ᵥ seqRun (Bs (M := M) h) w e₀ (r + 1)) ≤
        9 / 64 * q r := by
      intro r hr
      obtain ⟨hq1, hq2⟩ := hq r hr
      have h2 : avg M (fun w => e₀ ⬝ᵥ seqRun (Bs (M := M) h) w e₀ (r + 1)) =
          h ^ (r + 1) * (9 / 64) * avg M (pth (sg (M := M)) (9 / 64) 1 r) := by
        rw [← avg_mul_left]
        exact avg_congr fun e => dot_seqRun h _ r
      rw [h2]
      generalize avg M (pth (sg (M := M)) (9 / 64) 1 r) = Q at *
      have h3 : h ^ (r + 1) * Q ≤ q r := by
        rcases le_total 0 Q with h0 | h0
        · exact (mul_le_of_le_one_left h0 (pow_le_one₀ hh0 hh1)).trans hq1
        · exact (mul_le_mul_of_nonpos_right (by gcongr) h0).trans hq2
      linarith
    -- The second moments.
    have h4 : ∀ r < K, 657 / 4177 * (G ^ (r + 1) * (((M : ℝ) - r) * (1 + 2 / (M : ℝ)) ^ (r + 1) *
        avg M (pth (sg (M := M)) 1 (1152 / 4177) r) - (M + 1) * V ^ r)) ≤
          (((M + 2 : ℕ) : ℝ) - 1 - (r + 1 : ℕ)) * avg M (fun w =>
            seqRun (Bs (M := M) h) w e₀ (r + 1) ⬝ᵥ seqRun (Bs h) w e₀ (r + 1)) -
              (((M + 2 : ℕ) : ℝ) - 1) *
                (iid (Bs (M := M) h) (r + 1) e₀ / ((M + 2 : ℕ) : ℝ) ^ (r + 1)) := by
      intro r _
      have h5 : avg M (fun w =>
          seqRun (Bs (M := M) h) w e₀ (r + 1) ⬝ᵥ seqRun (Bs h) w e₀ (r + 1)) =
            657 / 4177 * (G ^ (r + 1) * (1 + 2 / (M : ℝ)) ^ (r + 1)) *
              avg M (pth (sg (M := M)) 1 (1152 / 4177) r) := by
        rw [← avg_mul_left]
        refine avg_congr fun e => ?_
        rw [norm_seqRun, hh, ← mul_pow, mul_pow _ (4096 / 4177 : ℝ), pow_succ (4096 / 4177 : ℝ)]
        have : (4096 / 4177 : ℝ) ^ r * (4177 / 4096) ^ r = 1 := by
          rw [← mul_pow]
          norm_num
        linear_combination (657 / 4177 * (G * (1 + 2 / (M : ℝ))) ^ (r + 1) *
          pth sg 1 (1152 / 4177) r (ord e)) * this
      have h6 : iid (Bs (M := M) h) (r + 1) e₀ / ((M + 2 : ℕ) : ℝ) ^ (r + 1) ≤
          657 / 4177 * (G ^ (r + 1) * V ^ r) := by
        rw [hn, div_le_iff₀ (by positivity), iid_succ]
        simp only [e₀, Matrix.cons_val_zero, Matrix.cons_val_one]
        calc h ^ 2 * ((9 / 64 * 1 ^ 2 + 0 ^ 2) * tT M h r + 3 / 4 * 1 * 0 * tE M h r) =
              h ^ 2 * (9 / 64) * tT M h r := by ring
          _ ≤ h ^ 2 * (9 / 64) * (73 / 64 * M * (G * (M + 2) * V) ^ r) := by
              gcongr
              exact (hT r).2.2
          _ = 657 / 4177 * (h ^ 2 * (4177 / 4096) * M) * (G * (M + 2) * V) ^ r := by ring
          _ = _ := by
              rw [hhM, mul_pow, mul_pow]
              ring
      have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ M + 1)
      rw [hn] at h7 ⊢
      rw [h5]
      push_cast
      rw [show (M : ℝ) + 2 - 1 - (r + 1) = M - r by ring, show (M : ℝ) + 2 - 1 = M + 1 by ring]
      linarith
    have hee : e₀ ⬝ᵥ e₀ = 1 := by simp [dotProduct, e₀]
    rw [sum_range_succ' _ K, sum_range_succ' _ K]
    have h8 := sum_le_sum fun r hr => h4 r (mem_range.mp hr)
    rw [← mul_sum] at h8
    have h9 : ∑ r ∈ range K, (((K + 1 : ℕ) : ℝ) - 1 - (r + 1 : ℕ)) *
        avg M (fun w => e₀ ⬝ᵥ seqRun (Bs (M := M) h) w e₀ (r + 1)) ≤
          ∑ r ∈ range K, ((K : ℝ) - 1 - r) * (9 / 64 * q r) := by
      refine sum_le_sum fun r hr => ?_
      have hr := mem_range.mp hr
      have h10 : (0 : ℝ) ≤ (K : ℝ) - 1 - r := by
        have : ((r + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hr
        push_cast at this
        linarith
      push_cast
      rw [show (K : ℝ) + 1 - 1 - (r + 1) = K - 1 - r by ring]
      exact mul_le_mul_of_nonneg_left (h1 r hr) h10
    have e1 : avg M (fun w => e₀ ⬝ᵥ seqRun (Bs (M := M) h) w e₀ 0) = 1 := by
      simp only [seqRun, hee, avg_const (Fintype.card_fin M)]
    have e2 : avg M (fun w => seqRun (Bs (M := M) h) w e₀ 0 ⬝ᵥ seqRun (Bs h) w e₀ 0) = 1 := by
      simp only [seqRun, hee, avg_const (Fintype.card_fin M)]
    have e3 : iid (Bs (M := M) h) 0 e₀ = 1 := by simp only [iid, hee]
    simp only [e1, e2, e3, pow_zero, div_one, Nat.cast_zero, sub_zero, mul_one, sub_self, add_zero]
    have e4 : ((K + 1 : ℕ) : ℝ) - 1 = K := by push_cast; ring
    rw [e4] at h9 ⊢
    linarith

end AutoMath.WeakVarAllK
