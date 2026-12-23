module

public import AutoMath.WeakVarAllK.HopNorm
public import AutoMath.WeakVarAllK.HopCriterion

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The hop chain

For `2 ≤ k ≤ 60` and `n, d ≥ 2 ^ (31 k)` the chain with `L = k - 2` hops and `2 ^ (31 k - 1)` jumps
violates the second Recht–Ré inequality.
-/

@[expose] public section

open Matrix Finset

namespace AutoMath.WeakVarAllK

open AutoMath.WeakVarK2 (WeakVarHolds)
open AutoMath.WeakVarSmallBand (run iid)

theorem jump_mulVec {L N Z : ℕ} (β ξ : ℝ) (c : Fin N ⊕ Fin Z) (v : Fin (L + 1) ⊕ Fin N → ℝ)
    (h0 : v (.inl (Fin.last L)) = 0) (h1 : ∀ r, v (.inr r) = 0) : jump β ξ c *ᵥ v = 0 := by
  rcases c with r | c
  · funext j
    rw [jump, two_mulVec, h0, h1]
    simp
  · simp [jump]

theorem fam_posSemidef {L N m Z : ℕ} {h : Fin L → ℝ} {β ξ : ℝ} (hh0 : ∀ i, 0 ≤ h i) (hβ0 : 0 ≤ β)
    (c : (Fin L × Bool × Fin m) ⊕ (Fin N ⊕ Fin Z)) :
    (fam (m := m) (N := N) (Z := Z) h β ξ c).PosSemidef := by
  rcases c with a | r | c
  · exact two_posSemidef (hh0 _) _ _ _ _
  · exact two_posSemidef hβ0 _ _ _ _
  · exact PosSemidef.zero

/-- The parameters of the chain. -/
theorem not_holds_of_params {L N m Z M d : ℕ} (hL : L ≤ 58) {h : Fin L → ℝ} {β ξ : ℝ}
    (hh0 : ∀ i, 0 ≤ h i) (hβ0 : 0 ≤ β)
    (hcard : L * (2 * m) + (N + Z) = M) (hKM : 6 * ((L + 1) * (L + 1 + 2)) ≤ M + 2)
    (hKM' : L + 1 + 1 ≤ M) (hd : L + 2 + N ≤ d)
    (hm : 0 < L → (M : ℝ) + 2 ≤ (4 * L + 1) * (2 * m)) (hm0 : 0 < L → 0 < m)
    (hh : ∀ i, 2 * (m : ℝ) * h i ^ 2 = ((M : ℝ) + 2) * (1 / (64 * ((i : ℝ) + 1) ^ 2)))
    (hβ : 2 * β ^ 2 = ((M : ℝ) + 2) / 2 ^ 18)
    (hξ : ξ ^ 2 * N = 2 * ((chainP L : ℝ) / 1500) * 2 ^ 18)
    (hP : 2 * ((chainP L : ℝ) / 1500) * ξ ^ 2 ≤ 1 / 2 ^ 18) :
    ¬ WeakVarHolds (M + 2) (L + 1 + 1) d := by
  have : NeZero M := ⟨by omega⟩
  have hn : (0 : ℝ) ≤ (M : ℝ) + 2 := by positivity
  have hp : 0 < chainP L := by
    unfold chainP
    positivity
  have hok := chainOk_all hL
  rw [chainOk, forceN_eq, Bool.and_eq_true] at hok
  have hcontr := hop_contr (N := N) hh hn
  have hD : ∀ r < L, ∀ t : Fin r → Fin L × Bool × Fin m, ∀ c : Fin N ⊕ Fin Z,
      jump β ξ c *ᵥ run (hop h) r t (start L N) = 0 := fun r hr t c =>
    jump_mulVec β ξ c _ (run_hop_zero r t _ hr) (run_hop_inr r t)
  have hD' : ∀ t : Fin L → Fin L × Bool × Fin m, ¬ Function.Injective t → ∀ c : Fin N ⊕ Fin Z,
      jump β ξ c *ᵥ run (hop h) L t (start L N) = 0 := fun t ht c =>
    jump_mulVec β ξ c _ (run_hop_injective L le_rfl t ht) (run_hop_inr L t)
  obtain ⟨J⟩ : Nonempty (Option (Fin (L + 1) ⊕ Fin N) ↪ Fin d) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  have hLr : (0 : ℝ) ≤ L := L.cast_nonneg
  refine not_holds_of_words (G := (3375 + L * (4 * L + 1)) / 1500) (H := (4 * L + 1) / 500)
    (μ := 9 / 10) ?_ hKM hKM' L.succ_pos (fam (m := m) (N := N) (Z := Z) h β ξ) (start L N)
    (fam_posSemidef hh0 hβ0) start_dot J (by norm_num) ?_ ?_ ?_ ?_ ?_
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    exact hcard
  · intro x
    have h1 := loop_le (Z := Z) hn hp hh hβ hξ hP (L + 2) 0 (10 ^ 15)
      (List.replicate L (10 ^ 15)) (List.length_replicate ..) _ hok.2 ?_ x
    · rwa [Nat.zero_add] at h1
    · intro x
      rw [iid, pow_zero, one_mul, ← wsq_one]
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [Pi.one_apply]
      rcases i with i | r
      · have h2 : (10 ^ 15 :: List.replicate L (10 ^ 15)).getD (i : ℕ) 0 = 10 ^ 15 := by
          have hi : (i : ℕ) < (List.replicate (L + 1) (10 ^ 15)).length := by
            rw [List.length_replicate]
            exact i.2
          rw [← List.replicate_succ, List.getD_eq_getElem _ _ hi, List.getElem_replicate]
        rw [wt, h2]
        norm_num
      · have hp' : (0 : ℝ) < chainP L := by exact_mod_cast hp
        rw [wt, le_div_iff₀ (by positivity)]
        have := div_le_succ (4 * 10 ^ 12 * chainP L) 3
        push_cast at this ⊢
        linarith
  · intro r hr
    rw [fam, repeat_jump _ _ hD hD' hr]
    have h1 := sum_repeat (H := (4 * (L : ℝ) + 1) / 500) hn hcontr (hop_single (N := N))
      (fun a => by positivity) (by positivity) (hop_fourth hh hn hm hm0) r (start L N)
    rwa [start_dot, mul_one] at h1
  · intro r hr
    rw [fam, iid_jump _ _ hD (Nat.lt_succ_iff.mp hr)]
    have h1 := iid_le hn hcontr r (start L N)
    rwa [start_dot, mul_one] at h1
  · refine le_trans ?_ (le_injective_jump _ _ hD')
    have h1 : ∀ t : Fin L → Fin L × Bool × Fin m, ((M : ℝ) + 2) * (chainP L / 1500) *
        run (hop h) L t (start L N) (.inl ⟨L, by omega⟩) ^ 2 ≤
          ∑ c : Fin N ⊕ Fin Z, (jump β ξ c *ᵥ run (hop h) L t (start L N)) ⬝ᵥ
            (jump β ξ c *ᵥ run (hop h) L t (start L N)) := by
      intro t
      rw [Fintype.sum_sum_type]
      refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun c _ => dot_self_nonneg _)
      simp only [jump, ← wsq_one, wsq_two (jump_ne _), run_hop_inr, Pi.one_apply, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
      change _ ≤ (N : ℝ) * (β ^ 2 * (ξ * run (hop h) L t (start L N) (.inl ⟨L, by omega⟩) +
        1 * 0) ^ 2 * (ξ ^ 2 * 1 + 1 ^ 2 * 1))
      generalize run (hop h) L t (start L N) (.inl ⟨L, by omega⟩) = u
      have h2 : (N : ℝ) * (β ^ 2 * (ξ * u + 1 * 0) ^ 2 * (ξ ^ 2 * 1 + 1 ^ 2 * 1)) =
          ((M : ℝ) + 2) * (chainP L / 1500) * u ^ 2 * (1 + ξ ^ 2) := by
        linear_combination β ^ 2 * u ^ 2 * (1 + ξ ^ 2) * hξ +
          (chainP L / 1500) * 2 ^ 18 * u ^ 2 * (1 + ξ ^ 2) * hβ
      rw [h2]
      exact le_mul_of_one_le_right (by positivity) (by linarith [sq_nonneg ξ])
    refine le_trans (le_of_eq ?_) (sum_le_sum fun t _ => h1 t)
    have h2 := sum_run_hop (N := N) hh L le_rfl
    rw [← mul_sum, pow_succ, ← h2, chainP]
    push_cast
    ring
  · push_cast
    rw [add_sub_cancel_right]
    linarith

/-- The parameters exist if `n` and `d` are at least `2 ^ (31 k)`. -/
theorem not_holds_chain {k n d : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 60) (hn : 2 ^ (31 * k) ≤ n)
    (hd : 2 ^ (31 * k) ≤ d) : ¬ WeakVarHolds n k d := by
  obtain ⟨L, rfl⟩ : ∃ L, k = L + 1 + 1 := ⟨k - 2, by omega⟩
  have hL : L ≤ 58 := by omega
  have hbig : 2 ^ 62 ≤ 2 ^ (31 * (L + 1 + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 2 := ⟨n - 2, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ (31 * (L + 1 + 1)) = 2 * N :=
    ⟨2 ^ (31 * (L + 1) + 30), by rw [← pow_succ']; congr 1⟩
  have hLL : L * L ≤ 58 * 58 := Nat.mul_le_mul hL hL
  have hok := chainOk_all hL
  rw [chainOk, forceN_eq, Bool.and_eq_true] at hok
  have hP := Nat.le_of_ble_eq_true hok.1
  rw [show L + 2 = L + 1 + 1 by rfl, hN] at hP
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨m, hm⟩ : ∃ m, m = (M + 2) / (8 * L) := ⟨_, rfl⟩
  have hm1 : 4 * (L * (2 * m)) ≤ M + 2 := by
    have := Nat.mul_div_le (M + 2) (8 * L)
    rw [← hm] at this
    linarith
  have hm2 : 0 < L → 4 * L ≤ m := fun h0 => by
    rw [hm, Nat.le_div_iff_mul_le (by omega)]
    calc 4 * L * (8 * L) = 32 * (L * L) := by ring
      _ ≤ M + 2 := by omega
  have hm3 : 0 < L → M + 2 ≤ (4 * L + 1) * (2 * m) := fun h0 => by
    have h1 := Nat.lt_mul_div_succ (M + 2) (by omega : 0 < 8 * L)
    rw [← hm] at h1
    have h2 := hm2 h0
    linarith
  have hn0 : (0 : ℝ) ≤ (M : ℝ) + 2 := by positivity
  refine not_holds_of_params (N := N) (m := m) (Z := M - L * (2 * m) - N) hL
    (h := fun i => √(((M : ℝ) + 2) * (1 / (64 * ((i : ℝ) + 1) ^ 2)) / (2 * m)))
    (β := √(((M : ℝ) + 2) / 2 ^ 18 / 2)) (ξ := √(2 * ((chainP L : ℝ) / 1500) * 2 ^ 18 / N))
    (fun i => Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by omega) ?_ (by omega) (by omega)
    (fun h0 => by exact_mod_cast hm3 h0) (fun h0 => by have := hm2 h0; omega) (fun i => ?_) ?_ ?_ ?_
  · calc 6 * ((L + 1) * (L + 1 + 2)) = 6 * (L * L) + 24 * L + 18 := by ring
      _ ≤ M + 2 := by omega
  · have h1 : (0 : ℝ) < m := by
      have := hm2 i.pos
      have := i.pos
      exact_mod_cast (by omega : 0 < m)
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  · rw [Real.sq_sqrt (by positivity)]
    ring
  · rw [Real.sq_sqrt (by positivity)]
    field_simp
  · rw [Real.sq_sqrt (by positivity), mul_div_assoc', div_le_div_iff₀ hNpos (by positivity)]
    have h1 : ((2 ^ 39 * (chainP L * chainP L) : ℕ) : ℝ) ≤ ((1500 ^ 2 * (2 * N) : ℕ) : ℝ) := by
      exact_mod_cast hP
    push_cast at h1
    linarith

end AutoMath.WeakVarAllK
