module

public import AutoMath.RechtRe4.Positivity
public import AutoMath.RechtRe5.Certificate

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Positivity of the Gram matrices: lower bound, trivial blocks

With `n = s + 6`, each Gram matrix is an explicit sum of rank-one matrices whose weights are
rational functions of `s` that are nonnegative for `0 ≤ s`.
-/

@[expose] public section

namespace AutoMath.RechtRe5

open RechtRe4 (IsGram)

/-- The weights of the factorization of the block `g` of `certL5`. -/
noncomputable def wgL (s : ℝ) : Fin 2 → ℝ :=
    ![(s + 2) * (s + 3) * (s + 4) * (s + 5) / (s + 6) ^ 4, 5 / 32]

/-- The factors of the block `g` of `certL5`. -/
def NgL (_s : ℝ) : Fin 2 → Fin 2 → ℝ :=
    ![![1, 0], ![0, 1]]

theorem wgL_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 2) : 0 ≤ wgL s r := by
  fin_cases r <;>
    simp only [wgL, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem gL_00 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).g00 =
      wgL s 0 * NgL s 0 0 * NgL s 0 0 + wgL s 1 * NgL s 1 0 * NgL s 1 0 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wgL, NgL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem gL_01 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).g01 =
      wgL s 0 * NgL s 0 0 * NgL s 0 1 + wgL s 1 * NgL s 1 0 * NgL s 1 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wgL, NgL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem gL_11 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).g11 =
      wgL s 0 * NgL s 0 1 * NgL s 0 1 + wgL s 1 * NgL s 1 1 * NgL s 1 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wgL, NgL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem gL_isGram {s : ℝ} (hs : 0 ≤ s) : IsGram (certL5 (s + 6)).G := by
  refine ⟨2, wgL s, NgL s, wgL_nonneg hs, fun i j => ?_⟩
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact gL_00 hs
  · exact gL_01 hs
  · exact (gL_01 hs).trans (by ring)
  · exact gL_11 hs

/-- The weights of the factorization of the block `h` of `certL5`. -/
noncomputable def whL (s : ℝ) : Fin 2 → ℝ :=
    ![7 / (16 * (s + 2)), 7 * (8 * s ^ 3 + 92 * s ^ 2 + 323 * s + 306) / (16 * (s + 2) * (s +
      6))]

/-- The factors of the block `h` of `certL5`. -/
def NhL (s : ℝ) : Fin 2 → Fin 2 → ℝ :=
    ![![2 * s + 4, 3], ![0, 1]]

theorem whL_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 2) : 0 ≤ whL s r := by
  fin_cases r <;>
    simp only [whL, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem hL_00 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).h00 =
      whL s 0 * NhL s 0 0 * NhL s 0 0 + whL s 1 * NhL s 1 0 * NhL s 1 0 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, whL, NhL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem hL_01 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).h01 =
      whL s 0 * NhL s 0 0 * NhL s 0 1 + whL s 1 * NhL s 1 0 * NhL s 1 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, whL, NhL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem hL_11 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).h11 =
      whL s 0 * NhL s 0 1 * NhL s 0 1 + whL s 1 * NhL s 1 1 * NhL s 1 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, whL, NhL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem hL_isGram {s : ℝ} (hs : 0 ≤ s) : IsGram (certL5 (s + 6)).H := by
  refine ⟨2, whL s, NhL s, whL_nonneg hs, fun i j => ?_⟩
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact hL_00 hs
  · exact hL_01 hs
  · exact (hL_01 hs).trans (by ring)
  · exact hL_11 hs

/-- The weights of the factorization of the block `t` of `certL5`. -/
noncomputable def wtL (s : ℝ) : Fin 5 → ℝ :=
    ![1 / (1024 * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) ^ 3), 1 / (2048 * (s + 2) * (s
      + 3) ^ 2 * (s + 4) ^ 2 * (s + 5) ^ 2 * (s + 6) ^ 2), 1 / (2048 * (s + 2) * (s + 3) ^ 2 *
      (s + 4) ^ 2 * (s + 5) ^ 2 * (s + 6) ^ 2 * (3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84) * (61 * s
      ^ 3 + 813 * s ^ 2 + 3336 * s + 3756)), (s + 6) / (1024 * (s + 2) * (s + 3) ^ 2 * (s + 4) *
      (s + 5) ^ 2 * (3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84) * (61 * s ^ 3 + 813 * s ^ 2 + 3336 * s
      + 3756) * (129177 * s ^ 12 + 4478106 * s ^ 11 + 63994864 * s ^ 10 + 519173726 * s ^ 9 +
      2878654655 * s ^ 8 + 12542582584 * s ^ 7 + 43731453880 * s ^ 6 + 110886055616 * s ^ 5 +
      192314228336 * s ^ 4 + 255222897664 * s ^ 3 + 312644224512 * s ^ 2 + 283108270080 * s +
      107389120512)), (s + 6) * (497115 * s ^ 16 + 22770726 * s ^ 15 + 456026234 * s ^ 14 +
      5355059434 * s ^ 13 + 41983097796 * s ^ 12 + 240284332018 * s ^ 11 + 1084803334366 * s ^
      10 + 4077530874470 * s ^ 9 + 12780662918201 * s ^ 8 + 31805884056760 * s ^ 7 +
      58887399560224 * s ^ 6 + 77167557825760 * s ^ 5 + 72476032980912 * s ^ 4 + 58641314359296
      * s ^ 3 + 48654633540096 * s ^ 2 + 28338136621056 * s + 5551651270656) / (4 * (s + 3) * (s
      + 4) ^ 2 * (s + 5) * (129177 * s ^ 12 + 4478106 * s ^ 11 + 63994864 * s ^ 10 + 519173726 *
      s ^ 9 + 2878654655 * s ^ 8 + 12542582584 * s ^ 7 + 43731453880 * s ^ 6 + 110886055616 * s
      ^ 5 + 192314228336 * s ^ 4 + 255222897664 * s ^ 3 + 312644224512 * s ^ 2 + 283108270080 *
      s + 107389120512))]

/-- The factors of the block `t` of `certL5`. -/
def NtL (s : ℝ) : Fin 5 → Fin 5 → ℝ :=
    ![![32 * s ^ 4 + 448 * s ^ 3 + 2272 * s ^ 2 + 4928 * s + 3840, 0, 0, -55 * s ^ 4 - 1012 * s
      ^ 3 - 6700 * s ^ 2 - 18624 * s - 17856, -8 * s ^ 4 - 113 * s ^ 3 - 488 * s ^ 2 - 564 * s +
      144], ![0, 32 * s ^ 5 + 640 * s ^ 4 + 4960 * s ^ 3 + 18560 * s ^ 2 + 33408 * s + 23040,
      -61 * s ^ 5 - 1240 * s ^ 4 - 9759 * s ^ 3 - 36864 * s ^ 2 - 66324 * s - 45072, -5 * s ^ 5
      + 8 * s ^ 4 + 385 * s ^ 3 + 568 * s ^ 2 - 3044 * s - 3792, -5 * s ^ 5 - 64 * s ^ 4 - 367 *
      s ^ 3 - 1248 * s ^ 2 - 2452 * s - 3984], ![0, 0, 183 * s ^ 8 + 4879 * s ^ 7 + 52349 * s ^
      6 + 291217 * s ^ 5 + 925476 * s ^ 4 + 1920216 * s ^ 3 + 3422352 * s ^ 2 + 5210640 * s +
      3786048, 15 * s ^ 8 + 2887 * s ^ 7 + 57277 * s ^ 6 + 432809 * s ^ 5 + 1295084 * s ^ 4 +
      98760 * s ^ 3 - 6262800 * s ^ 2 - 7245744 * s + 908352, 15 * s ^ 8 + 287 * s ^ 7 - 539 * s
      ^ 6 - 36735 * s ^ 5 - 218396 * s ^ 4 - 207336 * s ^ 3 + 1250448 * s ^ 2 + 2078736 * s +
      187200], ![0, 0, 0, 129177 * s ^ 12 + 4478106 * s ^ 11 + 63994864 * s ^ 10 + 519173726 * s
      ^ 9 + 2878654655 * s ^ 8 + 12542582584 * s ^ 7 + 43731453880 * s ^ 6 + 110886055616 * s ^
      5 + 192314228336 * s ^ 4 + 255222897664 * s ^ 3 + 312644224512 * s ^ 2 + 283108270080 * s
      + 107389120512, -53640 * s ^ 12 - 2391345 * s ^ 11 - 45992326 * s ^ 10 - 501408616 * s ^ 9
      - 3479409766 * s ^ 8 - 16517139711 * s ^ 7 - 56524429788 * s ^ 6 - 144648208552 * s ^ 5 -
      286118497696 * s ^ 4 - 456429395056 * s ^ 3 - 575801262144 * s ^ 2 - 482438446848 * s -
      184163017728], ![0, 0, 0, 0, 1]]

theorem wtL_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 5) : 0 ≤ wtL s r := by
  have hb0 : 0 < 3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84 := by
    nlinarith [sq_nonneg (s - 1), mul_nonneg hs (sq_nonneg (s - 1)), pow_nonneg hs 3]
  fin_cases r <;>
    simp only [wtL, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem tL_00 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t00 =
      wtL s 0 * NtL s 0 0 * NtL s 0 0 + wtL s 1 * NtL s 1 0 * NtL s 1 0 + wtL s 2 * NtL s 2 0 *
        NtL s 2 0 + wtL s 3 * NtL s 3 0 * NtL s 3 0 + wtL s 4 * NtL s 4 0 * NtL s 4 0 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tL_01 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t01 =
      wtL s 0 * NtL s 0 0 * NtL s 0 1 + wtL s 1 * NtL s 1 0 * NtL s 1 1 + wtL s 2 * NtL s 2 0 *
        NtL s 2 1 + wtL s 3 * NtL s 3 0 * NtL s 3 1 + wtL s 4 * NtL s 4 0 * NtL s 4 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tL_02 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t02 =
      wtL s 0 * NtL s 0 0 * NtL s 0 2 + wtL s 1 * NtL s 1 0 * NtL s 1 2 + wtL s 2 * NtL s 2 0 *
        NtL s 2 2 + wtL s 3 * NtL s 3 0 * NtL s 3 2 + wtL s 4 * NtL s 4 0 * NtL s 4 2 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tL_03 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t03 =
      wtL s 0 * NtL s 0 0 * NtL s 0 3 + wtL s 1 * NtL s 1 0 * NtL s 1 3 + wtL s 2 * NtL s 2 0 *
        NtL s 2 3 + wtL s 3 * NtL s 3 0 * NtL s 3 3 + wtL s 4 * NtL s 4 0 * NtL s 4 3 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tL_04 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t04 =
      wtL s 0 * NtL s 0 0 * NtL s 0 4 + wtL s 1 * NtL s 1 0 * NtL s 1 4 + wtL s 2 * NtL s 2 0 *
        NtL s 2 4 + wtL s 3 * NtL s 3 0 * NtL s 3 4 + wtL s 4 * NtL s 4 0 * NtL s 4 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tL_11 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t11 =
      wtL s 0 * NtL s 0 1 * NtL s 0 1 + wtL s 1 * NtL s 1 1 * NtL s 1 1 + wtL s 2 * NtL s 2 1 *
        NtL s 2 1 + wtL s 3 * NtL s 3 1 * NtL s 3 1 + wtL s 4 * NtL s 4 1 * NtL s 4 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tL_12 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t12 =
      wtL s 0 * NtL s 0 1 * NtL s 0 2 + wtL s 1 * NtL s 1 1 * NtL s 1 2 + wtL s 2 * NtL s 2 1 *
        NtL s 2 2 + wtL s 3 * NtL s 3 1 * NtL s 3 2 + wtL s 4 * NtL s 4 1 * NtL s 4 2 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tL_13 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t13 =
      wtL s 0 * NtL s 0 1 * NtL s 0 3 + wtL s 1 * NtL s 1 1 * NtL s 1 3 + wtL s 2 * NtL s 2 1 *
        NtL s 2 3 + wtL s 3 * NtL s 3 1 * NtL s 3 3 + wtL s 4 * NtL s 4 1 * NtL s 4 3 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tL_14 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t14 =
      wtL s 0 * NtL s 0 1 * NtL s 0 4 + wtL s 1 * NtL s 1 1 * NtL s 1 4 + wtL s 2 * NtL s 2 1 *
        NtL s 2 4 + wtL s 3 * NtL s 3 1 * NtL s 3 4 + wtL s 4 * NtL s 4 1 * NtL s 4 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tL_22 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t22 =
      wtL s 0 * NtL s 0 2 * NtL s 0 2 + wtL s 1 * NtL s 1 2 * NtL s 1 2 + wtL s 2 * NtL s 2 2 *
        NtL s 2 2 + wtL s 3 * NtL s 3 2 * NtL s 3 2 + wtL s 4 * NtL s 4 2 * NtL s 4 2 := by
  have hb0 : 0 < 3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84 := by
    nlinarith [sq_nonneg (s - 1), mul_nonneg hs (sq_nonneg (s - 1)), pow_nonneg hs 3]
  obtain ⟨q0, hq0⟩ : ∃ q, q = 3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84 := ⟨_, rfl⟩
  rw [← hq0] at hb0
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4, ← hq0]
  field_simp
  subst hq0
  ring

theorem tL_23 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t23 =
      wtL s 0 * NtL s 0 2 * NtL s 0 3 + wtL s 1 * NtL s 1 2 * NtL s 1 3 + wtL s 2 * NtL s 2 2 *
        NtL s 2 3 + wtL s 3 * NtL s 3 2 * NtL s 3 3 + wtL s 4 * NtL s 4 2 * NtL s 4 3 := by
  have hb0 : 0 < 3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84 := by
    nlinarith [sq_nonneg (s - 1), mul_nonneg hs (sq_nonneg (s - 1)), pow_nonneg hs 3]
  obtain ⟨q0, hq0⟩ : ∃ q, q = 3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84 := ⟨_, rfl⟩
  rw [← hq0] at hb0
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4, ← hq0]
  field_simp
  subst hq0
  ring

theorem tL_24 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t24 =
      wtL s 0 * NtL s 0 2 * NtL s 0 4 + wtL s 1 * NtL s 1 2 * NtL s 1 4 + wtL s 2 * NtL s 2 2 *
        NtL s 2 4 + wtL s 3 * NtL s 3 2 * NtL s 3 4 + wtL s 4 * NtL s 4 2 * NtL s 4 4 := by
  have hb0 : 0 < 3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84 := by
    nlinarith [sq_nonneg (s - 1), mul_nonneg hs (sq_nonneg (s - 1)), pow_nonneg hs 3]
  obtain ⟨q0, hq0⟩ : ∃ q, q = 3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84 := ⟨_, rfl⟩
  rw [← hq0] at hb0
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4, ← hq0]
  field_simp
  subst hq0
  ring

theorem tL_33 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t33 =
      wtL s 0 * NtL s 0 3 * NtL s 0 3 + wtL s 1 * NtL s 1 3 * NtL s 1 3 + wtL s 2 * NtL s 2 3 *
        NtL s 2 3 + wtL s 3 * NtL s 3 3 * NtL s 3 3 + wtL s 4 * NtL s 4 3 * NtL s 4 3 := by
  have hb0 : 0 < 3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84 := by
    nlinarith [sq_nonneg (s - 1), mul_nonneg hs (sq_nonneg (s - 1)), pow_nonneg hs 3]
  obtain ⟨q0, hq0⟩ : ∃ q, q = 3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84 := ⟨_, rfl⟩
  rw [← hq0] at hb0
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4, ← hq0]
  field_simp
  subst hq0
  ring

theorem tL_34 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t34 =
      wtL s 0 * NtL s 0 3 * NtL s 0 4 + wtL s 1 * NtL s 1 3 * NtL s 1 4 + wtL s 2 * NtL s 2 3 *
        NtL s 2 4 + wtL s 3 * NtL s 3 3 * NtL s 3 4 + wtL s 4 * NtL s 4 3 * NtL s 4 4 := by
  have hb0 : 0 < 3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84 := by
    nlinarith [sq_nonneg (s - 1), mul_nonneg hs (sq_nonneg (s - 1)), pow_nonneg hs 3]
  obtain ⟨q0, hq0⟩ : ∃ q, q = 3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84 := ⟨_, rfl⟩
  rw [← hq0] at hb0
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4, ← hq0]
  field_simp
  subst hq0
  ring

theorem tL_44 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).t44 =
      wtL s 0 * NtL s 0 4 * NtL s 0 4 + wtL s 1 * NtL s 1 4 * NtL s 1 4 + wtL s 2 * NtL s 2 4 *
        NtL s 2 4 + wtL s 3 * NtL s 3 4 * NtL s 3 4 + wtL s 4 * NtL s 4 4 * NtL s 4 4 := by
  have hb0 : 0 < 3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84 := by
    nlinarith [sq_nonneg (s - 1), mul_nonneg hs (sq_nonneg (s - 1)), pow_nonneg hs 3]
  obtain ⟨q0, hq0⟩ : ∃ q, q = 3 * s ^ 3 + 19 * s ^ 2 - 8 * s + 84 := ⟨_, rfl⟩
  rw [← hq0] at hb0
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wtL, NtL, Matrix.cons_val, h1, h2, h3, h4, ← hq0]
  field_simp
  subst hq0
  ring

theorem tL_isGram {s : ℝ} (hs : 0 ≤ s) : IsGram (certL5 (s + 6)).T := by
  refine ⟨5, wtL s, NtL s, wtL_nonneg hs, fun i j => ?_⟩
  rw [Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
  · exact tL_00 hs
  · exact tL_01 hs
  · exact tL_02 hs
  · exact tL_03 hs
  · exact tL_04 hs
  · exact (tL_01 hs).trans (by ring)
  · exact tL_11 hs
  · exact tL_12 hs
  · exact tL_13 hs
  · exact tL_14 hs
  · exact (tL_02 hs).trans (by ring)
  · exact (tL_12 hs).trans (by ring)
  · exact tL_22 hs
  · exact tL_23 hs
  · exact tL_24 hs
  · exact (tL_03 hs).trans (by ring)
  · exact (tL_13 hs).trans (by ring)
  · exact (tL_23 hs).trans (by ring)
  · exact tL_33 hs
  · exact tL_34 hs
  · exact (tL_04 hs).trans (by ring)
  · exact (tL_14 hs).trans (by ring)
  · exact (tL_24 hs).trans (by ring)
  · exact (tL_34 hs).trans (by ring)
  · exact tL_44 hs

end AutoMath.RechtRe5
