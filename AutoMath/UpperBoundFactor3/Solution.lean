module

public import AutoMath.UpperBoundFactor3.Family
public import AutoMath.UpperBoundFactor3.Phase
public import AutoMath.UpperBoundFactor3.Transfer

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Failure of the upper Recht–Ré bound for `m ≤ n < 3 / (1 - cos (2 π / m))`

Choose an angle `θ` slightly larger than `2 π / m` with `β = 1 - cos θ ≤ 3 / n`. This inequality is
what allows positive semidefinite matrices in the family of `Family.lean` with characteristic roots
`1, exp (± i θ)`. All products of `m` of them with distinct indices have the same expectation
`1 - κ ^ 2 t m` in the vector `(𝟙, 0)`, up to the factor `n`, and `t m < 0` by `Phase.lean`.
-/

@[expose] public section

namespace AutoMath.UpperBoundFactor3

theorem not_holds {m n d : ℕ} (hm : 7 ≤ m) (hmn : m ≤ n)
    (h : (n : ℝ) * (1 - Real.cos (2 * Real.pi / m)) < 3) (hd : n * (n - 1) / 2 ≤ d) :
    ¬ RechtReUpperHolds m n d ∧ ¬ RechtReHolds m n d := by
  have hn : (7 : ℝ) ≤ n := by exact_mod_cast hm.trans hmn
  obtain ⟨θ, h0, h1, h2, h3, h4⟩ := exists_angle hm hmn h
  have hπ := Real.pi_pos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hc1 : 0 < 1 - Real.cos θ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) h0
    rw [Real.cos_zero] at this
    linarith
  obtain ⟨κ, ε, hκ, p1, p2, p3⟩ := exists_params hn hc1 (by linarith) h4
  have hT := seqT_neg h0 (by linarith) h2 h3
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hvv : v n ⬝ᵥ v n = n := by
    rw [v_dot]
    simp [v]
  refine not_holds_of_expectation (by omega) hmn (A κ (1 - Real.cos θ) ε)
    (A_posSemidef hn p1 p2) (sum_A hn _ _ _) (K n) (fun i x hx => A_mem_K hn _ _ _ i hx)
    ((finrank_K hn).trans hd) (v n) (state_nil κ ε).mem (by rw [hvv]; linarith)
    (1 - κ ^ 2 * seqT θ m) (by nlinarith) fun t ht => ?_
  have := (state_prod hn p3 (seqS_zero θ) (seqT_zero θ) (seqS_succ hs.ne' hc1.ne')
    (seqT_succ hs.ne' hc1.ne') (List.ofFn t) (List.nodup_ofFn.2 ht)).sum
  rw [v_dot, this, hvv, List.length_ofFn, mul_comm]

/-- The elementary estimates `m < 3 m ^ 2 / (2 π ^ 2) < 3 / (1 - cos (2 π / m))`. -/
theorem bound_lt {m : ℕ} (hm : 7 ≤ m) :
    0 < 1 - Real.cos (2 * Real.pi / m) ∧ (m : ℝ) < 3 / (2 * Real.pi ^ 2) * (m : ℝ) ^ 2 ∧
      3 / (2 * Real.pi ^ 2) * (m : ℝ) ^ 2 < 3 / (1 - Real.cos (2 * Real.pi / m)) := by
  have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hπ := Real.pi_pos
  have hx : 0 < 2 * Real.pi / m := by positivity
  have hc : 0 < 1 - Real.cos (2 * Real.pi / m) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by rw [div_le_iff₀ (by linarith)]; nlinarith) hx
    rw [Real.cos_zero] at this
    linarith
  refine ⟨hc, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    have : 2 * Real.pi ^ 2 < 3 * m := by nlinarith [Real.pi_lt_d2]
    nlinarith
  · have h := Real.one_sub_sq_div_two_lt_cos hx.ne'
    have e : 3 / (2 * Real.pi ^ 2) * (m : ℝ) ^ 2 = 3 / ((2 * Real.pi / m) ^ 2 / 2) := by
      field_simp
    rw [e]
    exact div_lt_div_of_pos_left three_pos hc (by linarith)

theorem target_proof : TargetProp := by
  refine ⟨fun m n d hm hmn h hd => not_holds hm hmn h hd, fun m n d hm hmn hd H => ?_,
    fun m N hm H => ?_⟩
  · obtain ⟨hc, -, h2⟩ := bound_lt hm
    have key : 3 / (1 - Real.cos (2 * Real.pi / m)) ≤ n := by
      by_contra hlt
      rw [not_le, lt_div_iff₀ hc] at hlt
      obtain ⟨u1, u2⟩ := not_holds hm hmn hlt hd
      exact H.elim u1 u2
    exact ⟨key, h2.trans_le key⟩
  · obtain ⟨hc, h1, h2⟩ := bound_lt hm
    have key : 3 / (1 - Real.cos (2 * Real.pi / m)) ≤ N := by
      by_contra hlt
      rw [not_le] at hlt
      -- the upper bound fails for `n = max N m`
      have hlt' : ((max N m : ℕ) : ℝ) < 3 / (1 - Real.cos (2 * Real.pi / m)) := by
        rw [Nat.cast_max]
        exact max_lt hlt (h1.trans h2)
      rw [lt_div_iff₀ hc] at hlt'
      exact (not_holds (d := max N m * (max N m - 1) / 2 + 1) hm (le_max_right N m) hlt'
        (Nat.le_succ _)).1 (H _ _ (le_max_left N m) (le_max_right N m) (Nat.le_add_left 1 _))
    exact ⟨Nat.ceil_le.2 key, h2.trans_le key⟩

end AutoMath.UpperBoundFactor3
