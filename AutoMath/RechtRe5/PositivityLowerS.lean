module

public import AutoMath.RechtRe4.Positivity
public import AutoMath.RechtRe5.Certificate

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Positivity of the Gram matrices: lower bound, standard block of the variables

With `n = s + 6`, each Gram matrix is an explicit sum of rank-one matrices whose weights are
rational functions of `s` that are nonnegative for `0 ≤ s`.
-/

@[expose] public section

namespace AutoMath.RechtRe5

open RechtRe4 (IsGram)

/-- The weights of the factorization of the block `s` of `certL5`. -/
noncomputable def wsL (s : ℝ) : Fin 4 → ℝ :=
    ![1 / (16 * (s + 3) ^ 2 * (s + 5) * (39 * s ^ 3 + 340 * s ^ 2 + 868 * s + 736)), (s + 4) /
      ((s + 2) * (s + 3) ^ 2 * (s + 6) * (39 * s ^ 3 + 340 * s ^ 2 + 868 * s + 736) * (17 * s ^
      4 + 159 * s ^ 3 + 492 * s ^ 2 + 468 * s + 32)), 1 / (112 * (s + 2) * (s + 3) ^ 2 * (s + 4)
      * (s + 5) * (17 * s ^ 4 + 159 * s ^ 3 + 492 * s ^ 2 + 468 * s + 32) * (8 * s ^ 7 + 532 * s
      ^ 6 + 8087 * s ^ 5 + 51071 * s ^ 4 + 152530 * s ^ 3 + 211092 * s ^ 2 + 111064 * s +
      2592)), (56 * s ^ 13 + 6076 * s ^ 12 + 237007 * s ^ 11 + 4877332 * s ^ 10 + 59776892 * s ^
      9 + 463888726 * s ^ 8 + 2353688473 * s ^ 7 + 7887252994 * s ^ 6 + 17259459028 * s ^ 5 +
      23722874728 * s ^ 4 + 18746649984 * s ^ 3 + 6814235392 * s ^ 2 + 384315392 * s + 4700160)
      / (112 * (s + 3) ^ 2 * (s + 4) * (s + 6) * (8 * s ^ 7 + 532 * s ^ 6 + 8087 * s ^ 5 + 51071
      * s ^ 4 + 152530 * s ^ 3 + 211092 * s ^ 2 + 111064 * s + 2592))]

/-- The factors of the block `s` of `certL5`. -/
def NsL (s : ℝ) : Fin 4 → Fin 5 → ℝ :=
    ![![-32 * s ^ 4 - 368 * s ^ 3 - 1480 * s ^ 2 - 2592 * s - 1960, 64 * s ^ 4 + 725 * s ^ 3 +
      2929 * s ^ 2 + 5294 * s + 3912, 78 * s ^ 4 + 914 * s ^ 3 + 3776 * s ^ 2 + 6680 * s + 4416,
      14 * s ^ 4 + 146 * s ^ 3 + 608 * s ^ 2 + 1400 * s + 1216, -43 * s ^ 3 - 239 * s ^ 2 + 14 *
      s + 712], ![28 * s ^ 6 + 440 * s ^ 5 + 2770 * s ^ 4 + 8778 * s ^ 3 + 14048 * s ^ 2 + 10456
      * s + 2480, -56 * s ^ 6 - 924 * s ^ 5 - 5796 * s ^ 4 - 17598 * s ^ 3 - 27118 * s ^ 2 -
      19908 * s - 5040, 0, 17 * s ^ 6 + 295 * s ^ 5 + 1968 * s ^ 4 + 6312 * s ^ 3 + 9680 * s ^ 2
      + 5872 * s + 384, -39 * s ^ 6 - 629 * s ^ 5 - 3828 * s ^ 4 - 11286 * s ^ 3 - 17438 * s ^ 2
      - 14036 * s - 4656], ![-28 * s ^ 9 - 2410 * s ^ 8 - 46434 * s ^ 7 - 420242 * s ^ 6 -
      2148626 * s ^ 5 - 6563428 * s ^ 4 - 11809952 * s ^ 3 - 11459984 * s ^ 2 - 4679776 * s -
      113280, 56 * s ^ 9 + 4116 * s ^ 8 + 83349 * s ^ 7 + 798448 * s ^ 6 + 4249497 * s ^ 5 +
      13241578 * s ^ 4 + 23933476 * s ^ 3 + 23192008 * s ^ 2 + 9456384 * s + 217728, 0, 0, 56 *
      s ^ 9 + 4116 * s ^ 8 + 83349 * s ^ 7 + 798448 * s ^ 6 + 4249497 * s ^ 5 + 13241578 * s ^ 4
      + 23933476 * s ^ 3 + 23192008 * s ^ 2 + 9456384 * s + 217728], ![1, 0, 0, 0, 0]]

theorem wsL_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 4) : 0 ≤ wsL s r := by
  fin_cases r <;>
    simp only [wsL, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem sL_00 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s00 =
      wsL s 0 * NsL s 0 0 * NsL s 0 0 + wsL s 1 * NsL s 1 0 * NsL s 1 0 + wsL s 2 * NsL s 2 0 *
        NsL s 2 0 + wsL s 3 * NsL s 3 0 * NsL s 3 0 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_01 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s01 =
      wsL s 0 * NsL s 0 0 * NsL s 0 1 + wsL s 1 * NsL s 1 0 * NsL s 1 1 + wsL s 2 * NsL s 2 0 *
        NsL s 2 1 + wsL s 3 * NsL s 3 0 * NsL s 3 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_02 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s02 =
      wsL s 0 * NsL s 0 0 * NsL s 0 2 + wsL s 1 * NsL s 1 0 * NsL s 1 2 + wsL s 2 * NsL s 2 0 *
        NsL s 2 2 + wsL s 3 * NsL s 3 0 * NsL s 3 2 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_03 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s03 =
      wsL s 0 * NsL s 0 0 * NsL s 0 3 + wsL s 1 * NsL s 1 0 * NsL s 1 3 + wsL s 2 * NsL s 2 0 *
        NsL s 2 3 + wsL s 3 * NsL s 3 0 * NsL s 3 3 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_04 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s04 =
      wsL s 0 * NsL s 0 0 * NsL s 0 4 + wsL s 1 * NsL s 1 0 * NsL s 1 4 + wsL s 2 * NsL s 2 0 *
        NsL s 2 4 + wsL s 3 * NsL s 3 0 * NsL s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_11 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s11 =
      wsL s 0 * NsL s 0 1 * NsL s 0 1 + wsL s 1 * NsL s 1 1 * NsL s 1 1 + wsL s 2 * NsL s 2 1 *
        NsL s 2 1 + wsL s 3 * NsL s 3 1 * NsL s 3 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_12 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s12 =
      wsL s 0 * NsL s 0 1 * NsL s 0 2 + wsL s 1 * NsL s 1 1 * NsL s 1 2 + wsL s 2 * NsL s 2 1 *
        NsL s 2 2 + wsL s 3 * NsL s 3 1 * NsL s 3 2 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_13 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s13 =
      wsL s 0 * NsL s 0 1 * NsL s 0 3 + wsL s 1 * NsL s 1 1 * NsL s 1 3 + wsL s 2 * NsL s 2 1 *
        NsL s 2 3 + wsL s 3 * NsL s 3 1 * NsL s 3 3 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_14 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s14 =
      wsL s 0 * NsL s 0 1 * NsL s 0 4 + wsL s 1 * NsL s 1 1 * NsL s 1 4 + wsL s 2 * NsL s 2 1 *
        NsL s 2 4 + wsL s 3 * NsL s 3 1 * NsL s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_22 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s22 =
      wsL s 0 * NsL s 0 2 * NsL s 0 2 + wsL s 1 * NsL s 1 2 * NsL s 1 2 + wsL s 2 * NsL s 2 2 *
        NsL s 2 2 + wsL s 3 * NsL s 3 2 * NsL s 3 2 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_23 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s23 =
      wsL s 0 * NsL s 0 2 * NsL s 0 3 + wsL s 1 * NsL s 1 2 * NsL s 1 3 + wsL s 2 * NsL s 2 2 *
        NsL s 2 3 + wsL s 3 * NsL s 3 2 * NsL s 3 3 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_24 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s24 =
      wsL s 0 * NsL s 0 2 * NsL s 0 4 + wsL s 1 * NsL s 1 2 * NsL s 1 4 + wsL s 2 * NsL s 2 2 *
        NsL s 2 4 + wsL s 3 * NsL s 3 2 * NsL s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_33 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s33 =
      wsL s 0 * NsL s 0 3 * NsL s 0 3 + wsL s 1 * NsL s 1 3 * NsL s 1 3 + wsL s 2 * NsL s 2 3 *
        NsL s 2 3 + wsL s 3 * NsL s 3 3 * NsL s 3 3 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_34 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s34 =
      wsL s 0 * NsL s 0 3 * NsL s 0 4 + wsL s 1 * NsL s 1 3 * NsL s 1 4 + wsL s 2 * NsL s 2 3 *
        NsL s 2 4 + wsL s 3 * NsL s 3 3 * NsL s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_44 {s : ℝ} (hs : 0 ≤ s) :
    (certL5 (s + 6)).s44 =
      wsL s 0 * NsL s 0 4 * NsL s 0 4 + wsL s 1 * NsL s 1 4 * NsL s 1 4 + wsL s 2 * NsL s 2 4 *
        NsL s 2 4 + wsL s 3 * NsL s 3 4 * NsL s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certL5, wsL, NsL, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sL_isGram {s : ℝ} (hs : 0 ≤ s) : IsGram (certL5 (s + 6)).S := by
  refine ⟨4, wsL s, NsL s, wsL_nonneg hs, fun i j => ?_⟩
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
  · exact sL_00 hs
  · exact sL_01 hs
  · exact sL_02 hs
  · exact sL_03 hs
  · exact sL_04 hs
  · exact (sL_01 hs).trans (by ring)
  · exact sL_11 hs
  · exact sL_12 hs
  · exact sL_13 hs
  · exact sL_14 hs
  · exact (sL_02 hs).trans (by ring)
  · exact (sL_12 hs).trans (by ring)
  · exact sL_22 hs
  · exact sL_23 hs
  · exact sL_24 hs
  · exact (sL_03 hs).trans (by ring)
  · exact (sL_13 hs).trans (by ring)
  · exact (sL_23 hs).trans (by ring)
  · exact sL_33 hs
  · exact sL_34 hs
  · exact (sL_04 hs).trans (by ring)
  · exact (sL_14 hs).trans (by ring)
  · exact (sL_24 hs).trans (by ring)
  · exact (sL_34 hs).trans (by ring)
  · exact sL_44 hs

end AutoMath.RechtRe5
