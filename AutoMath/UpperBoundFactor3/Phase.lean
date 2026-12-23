module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The scalar recursion and the choice of the parameters

For an angle `θ` put `β = 1 - cos θ`. The recursion
`s (j + 1) = 1 + (1 - 2 β) s j - 2 β t j`, `t (j + 1) = t j + s j` with `s 0 = t 0 = 0` has the
solution `s j = sin (j θ) / sin θ`, `2 β t j = 1 - s j + s (j - 1)`. If `2 π < m θ` and
`(m - 1) θ < 2 π`, then `t m < 0`.
-/

@[expose] public section

namespace AutoMath.UpperBoundFactor3

/-- The first sequence of the recursion. -/
noncomputable def seqS (θ : ℝ) (j : ℕ) : ℝ := Real.sin (j * θ) / Real.sin θ

/-- The second sequence of the recursion. -/
noncomputable def seqT (θ : ℝ) (j : ℕ) : ℝ :=
  (Real.sin θ - Real.sin (j * θ) + Real.sin (j * θ - θ)) / (2 * (1 - Real.cos θ) * Real.sin θ)

theorem seqS_zero (θ : ℝ) : seqS θ 0 = 0 := by simp [seqS]

theorem seqT_zero (θ : ℝ) : seqT θ 0 = 0 := by simp [seqT]

theorem seqT_succ {θ : ℝ} (hs : Real.sin θ ≠ 0) (hc : 1 - Real.cos θ ≠ 0) (j : ℕ) :
    seqT θ (j + 1) = seqT θ j + seqS θ j := by
  have h : ((j + 1 : ℕ) : ℝ) * θ = j * θ + θ := by push_cast; ring
  rw [seqT, seqT, seqS, h, add_sub_cancel_right, Real.sin_add, Real.sin_sub]
  field_simp
  ring

theorem seqS_succ {θ : ℝ} (hs : Real.sin θ ≠ 0) (hc : 1 - Real.cos θ ≠ 0) (j : ℕ) :
    seqS θ (j + 1) =
      1 + (1 - 2 * (1 - Real.cos θ)) * seqS θ j - 2 * (1 - Real.cos θ) * seqT θ j := by
  have h : ((j + 1 : ℕ) : ℝ) * θ = j * θ + θ := by push_cast; ring
  rw [seqT, seqS, seqS, h, Real.sin_add, Real.sin_sub]
  field_simp
  ring

/-- If `2 π` lies strictly between `(m - 1) θ` and `m θ`, then `t m < 0`. -/
theorem seqT_neg {θ : ℝ} {m : ℕ} (h0 : 0 < θ) (hπ : θ < Real.pi) (h1 : 2 * Real.pi < m * θ)
    (h2 : (m - 1) * θ < 2 * Real.pi) : seqT θ m < 0 := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hc : 0 < 1 - Real.cos θ := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
    rw [Real.cos_zero] at this
    linarith
  -- `a = m θ - 2 π` and `b = θ - a` are positive, and `sin (a + b) < sin a + sin b`.
  obtain ⟨a, ha⟩ : ∃ a, a = m * θ - 2 * Real.pi := ⟨_, rfl⟩
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < θ - a := by linarith
  have e1 : Real.sin (m * θ) = Real.sin a := by rw [ha, Real.sin_sub_two_pi]
  have e2 : Real.sin (m * θ - θ) = -Real.sin (θ - a) := by
    rw [← Real.sin_neg, neg_sub, ha, ← Real.sin_sub_two_pi (m * θ - θ)]
    congr 1
    ring
  have key : Real.sin θ < Real.sin a + Real.sin (θ - a) := by
    have h : Real.sin θ = Real.sin a * Real.cos (θ - a) + Real.cos a * Real.sin (θ - a) := by
      rw [← Real.sin_add, add_sub_cancel]
    have p1 : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith)
    have p2 : 0 < Real.sin (θ - a) := Real.sin_pos_of_pos_of_lt_pi hb0 (by linarith)
    have c1 : Real.cos a < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) ha0
      rwa [Real.cos_zero] at this
    nlinarith [Real.cos_le_one (θ - a)]
  rw [seqT, e1, e2]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- The choice of the angle. -/
theorem exists_angle {m n : ℕ} (hm : 7 ≤ m) (hmn : m ≤ n)
    (h : (n : ℝ) * (1 - Real.cos (2 * Real.pi / m)) < 3) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 2 ∧ 2 * Real.pi < m * θ ∧ (m - 1) * θ < 2 * Real.pi ∧
      (n : ℝ) * (1 - Real.cos θ) ≤ 3 := by
  have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hm.trans hmn
  have hπ := Real.pi_pos
  have hn3 : 3 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hn0 : 0 < 3 / (n : ℝ) := by positivity
  have hcos : Real.cos (Real.arccos (1 - 3 / n)) = 1 - 3 / n :=
    Real.cos_arccos (by linarith) (by linarith)
  have hle : 2 * Real.pi / m ≤ Real.pi := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlt : 2 * Real.pi / m < Real.arccos (1 - 3 / n) := by
    refine (Real.strictAntiOn_cos.lt_iff_gt
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ ⟨by positivity, hle⟩).1 ?_
    rw [hcos]
    have : 1 - Real.cos (2 * Real.pi / m) < 3 / n := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    linarith
  have hlt' : 2 * Real.pi / m < 2 * Real.pi / (m - 1 / 2) :=
    div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = min (Real.arccos (1 - 3 / n)) (2 * Real.pi / (m - 1 / 2)) := ⟨_, rfl⟩
  have h1 : 2 * Real.pi / m < θ := hθ ▸ lt_min hlt hlt'
  have h2 : θ ≤ 2 * Real.pi / (m - 1 / 2) := hθ ▸ min_le_right _ _
  have h3 : θ ≤ Real.arccos (1 - 3 / n) := hθ ▸ min_le_left _ _
  have h0 : 0 < θ := lt_trans (by positivity) h1
  rw [le_div_iff₀ (by linarith)] at h2
  rw [div_lt_iff₀ (by linarith)] at h1
  refine ⟨θ, h0, by nlinarith, by linarith, by linarith, ?_⟩
  have h4 := Real.cos_le_cos_of_nonneg_of_le_pi h0.le (Real.arccos_le_pi _) h3
  rw [hcos] at h4
  have h5 : (n : ℝ) * (3 / n) = 3 := by field_simp
  nlinarith

/-- The choice of the other two parameters. The largest admissible values of `κ ^ 2` and `ε ^ 2` are
multiplied by the same factor `r ≤ 1`. -/
theorem exists_params {N β : ℝ} (hN : 7 ≤ N) (h0 : 0 < β) (h1 : β < 1) (h3 : N * β ≤ 3) :
    ∃ κ ε : ℝ, κ ≠ 0 ∧ (N - 1) * κ ^ 2 ≤ 1 + β * (N - 2) ∧
      2 * (N - 3) * ε ^ 2 ≤ (N - 2) * (1 - β) ∧
        κ ^ 2 + 4 * N * ε ^ 2 / ((N - 1) * (N - 2)) = 2 * β := by
  have n1 : 0 < N - 1 := by linarith
  have n2 : 0 < N - 2 := by linarith
  have n3 : 0 < N - 3 := by linarith
  have b1 : 0 < 1 - β := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = (1 + β * (N - 2)) / (N - 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (N - 2) * (1 - β) / (2 * (N - 3)) := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; positivity
  have e0 : 0 < e := by rw [he]; positivity
  have hsat : k + 4 * N * e / ((N - 1) * (N - 2)) = 2 * β + (3 - N * β) / (N - 3) := by
    rw [hk, he]
    field_simp
    ring
  obtain ⟨M, hM⟩ : ∃ M, M = k + 4 * N * e / ((N - 1) * (N - 2)) := ⟨_, rfl⟩
  have M0 : 2 * β ≤ M := by
    have : 0 ≤ (3 - N * β) / (N - 3) := div_nonneg (by linarith) n3.le
    linarith
  have Mpos : 0 < M := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * β / M := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r1 : r ≤ 1 := by rw [hr, div_le_one Mpos]; exact M0
  have hκ : √(r * k) ^ 2 = r * k := Real.sq_sqrt (by positivity)
  have hε : √(r * e) ^ 2 = r * e := Real.sq_sqrt (by positivity)
  refine ⟨√(r * k), √(r * e), (Real.sqrt_pos.2 (by positivity)).ne', ?_, ?_, ?_⟩
  · have : (N - 1) * k = 1 + β * (N - 2) := by rw [hk]; field_simp
    rw [hκ, ← this]
    nlinarith [mul_pos n1 k0]
  · have : 2 * (N - 3) * e = (N - 2) * (1 - β) := by rw [he]; field_simp
    rw [hε, ← this]
    nlinarith [mul_pos n3 e0]
  · have : r * M = 2 * β := by rw [hr]; field_simp
    rw [hκ, hε, ← this, hM]
    ring

end AutoMath.UpperBoundFactor3
