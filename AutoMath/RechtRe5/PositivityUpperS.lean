module

public import AutoMath.RechtRe4.Positivity
public import AutoMath.RechtRe5.Certificate

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Positivity of the Gram matrices: upper bound, standard block of the variables

With `n = s + 6`, each Gram matrix is an explicit sum of rank-one matrices whose weights are
rational functions of `s` that are nonnegative for `0 ≤ s`.
-/

@[expose] public section

namespace AutoMath.RechtRe5

open RechtRe4 (IsGram)

/-- The weights of the factorization of the block `s` of `certU5`. -/
noncomputable def wsU (s : ℝ) : Fin 4 → ℝ :=
    ![1 / (12 * (s + 3) ^ 2 * (s + 5) * (s + 6) ^ 6 * (4 * s ^ 3 + 25 * s ^ 2 + 42 * s + 64)),
      (s + 4) / (3 * (s + 3) ^ 2 * (s + 6) ^ 6 * (4 * s ^ 3 + 25 * s ^ 2 + 42 * s + 64) * (44 *
      s ^ 6 + 583 * s ^ 5 + 3183 * s ^ 4 + 9662 * s ^ 3 + 18292 * s ^ 2 + 21432 * s + 13824)), 1
      / (4 * (s + 3) ^ 2 * (s + 4) ^ 2 * (s + 5) * (s + 6) ^ 6 * (44 * s ^ 6 + 583 * s ^ 5 +
      3183 * s ^ 4 + 9662 * s ^ 3 + 18292 * s ^ 2 + 21432 * s + 13824) * (1999 * s ^ 13 + 110717
      * s ^ 12 + 2728500 * s ^ 11 + 39652148 * s ^ 10 + 379420088 * s ^ 9 + 2527706892 * s ^ 8 +
      12096304300 * s ^ 7 + 42331203024 * s ^ 6 + 109309759024 * s ^ 5 + 208280851200 * s ^ 4 +
      288476562060 * s ^ 3 + 277389022068 * s ^ 2 + 164604645072 * s + 42613681392)), (473 * s ^
      20 + 43717 * s ^ 19 + 1872462 * s ^ 18 + 49225810 * s ^ 17 + 888694713 * s ^ 16 +
      11696754825 * s ^ 15 + 116402897912 * s ^ 14 + 897033666880 * s ^ 13 + 5440087555072 * s ^
      12 + 26247907725312 * s ^ 11 + 101471758614772 * s ^ 10 + 315547838071108 * s ^ 9 +
      790086412962816 * s ^ 8 + 1588960748766356 * s ^ 7 + 2548491041503740 * s ^ 6 +
      3213618267481560 * s ^ 5 + 3106553813278056 * s ^ 4 + 2206750426123680 * s ^ 3 +
      1072450046563488 * s ^ 2 + 311358675845376 * s + 38768877476352) / ((s + 3) ^ 2 * (s + 4)
      ^ 2 * (s + 6) * (1999 * s ^ 13 + 110717 * s ^ 12 + 2728500 * s ^ 11 + 39652148 * s ^ 10 +
      379420088 * s ^ 9 + 2527706892 * s ^ 8 + 12096304300 * s ^ 7 + 42331203024 * s ^ 6 +
      109309759024 * s ^ 5 + 208280851200 * s ^ 4 + 288476562060 * s ^ 3 + 277389022068 * s ^ 2
      + 164604645072 * s + 42613681392))]

/-- The factors of the block `s` of `certU5`. -/
def NsU (s : ℝ) : Fin 4 → Fin 5 → ℝ :=
    ![![-6 * s ^ 7 - 166 * s ^ 6 - 1872 * s ^ 5 - 11102 * s ^ 4 - 37914 * s ^ 3 - 80676 * s ^ 2
      - 120312 * s - 110160, 11 * s ^ 7 + 287 * s ^ 6 + 3054 * s ^ 5 + 17140 * s ^ 4 + 56380 * s
      ^ 3 + 121722 * s ^ 2 + 192402 * s + 172584, 24 * s ^ 7 + 654 * s ^ 6 + 7290 * s ^ 5 +
      42936 * s ^ 4 + 145440 * s ^ 3 + 295488 * s ^ 2 + 370656 * s + 248832, 8 * s ^ 7 + 206 * s
      ^ 6 + 2170 * s ^ 5 + 12232 * s ^ 4 + 41088 * s ^ 3 + 86400 * s ^ 2 + 104544 * s + 41472,
      -5 * s ^ 7 - 161 * s ^ 6 - 2066 * s ^ 5 - 13564 * s ^ 4 - 47972 * s ^ 3 - 87366 * s ^ 2 -
      73710 * s - 34776], ![24 * s ^ 9 + 668 * s ^ 8 + 7808 * s ^ 7 + 50488 * s ^ 6 + 201964 * s
      ^ 5 + 531888 * s ^ 4 + 946008 * s ^ 3 + 1121904 * s ^ 2 + 837216 * s + 171072, -52 * s ^ 9
      - 1520 * s ^ 8 - 18568 * s ^ 7 - 124532 * s ^ 6 - 510256 * s ^ 5 - 1360856 * s ^ 4 -
      2476800 * s ^ 3 - 3103200 * s ^ 2 - 2444040 * s - 914976, 0, 44 * s ^ 9 + 1375 * s ^ 8 +
      18429 * s ^ 7 + 139424 * s ^ 6 + 661900 * s ^ 5 + 2081712 * s ^ 4 + 4462128 * s ^ 3 +
      6514560 * s ^ 2 + 6122304 * s + 2985984, -8 * s ^ 9 - 145 * s ^ 8 - 139 * s ^ 7 + 14892 *
      s ^ 6 + 151644 * s ^ 5 + 720856 * s ^ 4 + 1985328 * s ^ 3 + 3411360 * s ^ 2 + 3678264 * s
      + 2071008], ![-1014 * s ^ 16 - 67438 * s ^ 15 - 2047808 * s ^ 14 - 37731136 * s ^ 13 -
      472587322 * s ^ 12 - 4270926330 * s ^ 11 - 28846244332 * s ^ 10 - 148810154864 * s ^ 9 -
      594202903952 * s ^ 8 - 1849737275216 * s ^ 7 - 4496700471156 * s ^ 6 - 8497053662328 * s ^
      5 - 12307844083968 * s ^ 4 - 13264680149568 * s ^ 3 - 10016053144128 * s ^ 2 -
      4663750089600 * s - 960264460800, 1999 * s ^ 16 + 132706 * s ^ 15 + 4026347 * s ^ 14 +
      74190280 * s ^ 13 + 930048132 * s ^ 12 + 8418381780 * s ^ 11 + 56981186736 * s ^ 10 +
      294710990228 * s ^ 9 + 1180135095104 * s ^ 8 + 3684558927824 * s ^ 7 + 8983854031372 * s ^
      6 + 17028733685880 * s ^ 5 + 24752427227820 * s ^ 4 + 26795700638784 * s ^ 3 +
      20367609357456 * s ^ 2 + 9605570219136 * s + 2045456706816, 0, 0, 1999 * s ^ 16 + 132706 *
      s ^ 15 + 4026347 * s ^ 14 + 74190280 * s ^ 13 + 930048132 * s ^ 12 + 8418381780 * s ^ 11 +
      56981186736 * s ^ 10 + 294710990228 * s ^ 9 + 1180135095104 * s ^ 8 + 3684558927824 * s ^
      7 + 8983854031372 * s ^ 6 + 17028733685880 * s ^ 5 + 24752427227820 * s ^ 4 +
      26795700638784 * s ^ 3 + 20367609357456 * s ^ 2 + 9605570219136 * s + 2045456706816], ![1,
      0, 0, 0, 0]]

theorem wsU_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 4) : 0 ≤ wsU s r := by
  fin_cases r <;>
    simp only [wsU, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem sU_00 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s00 =
      wsU s 0 * NsU s 0 0 * NsU s 0 0 + wsU s 1 * NsU s 1 0 * NsU s 1 0 + wsU s 2 * NsU s 2 0 *
        NsU s 2 0 + wsU s 3 * NsU s 3 0 * NsU s 3 0 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_01 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s01 =
      wsU s 0 * NsU s 0 0 * NsU s 0 1 + wsU s 1 * NsU s 1 0 * NsU s 1 1 + wsU s 2 * NsU s 2 0 *
        NsU s 2 1 + wsU s 3 * NsU s 3 0 * NsU s 3 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_02 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s02 =
      wsU s 0 * NsU s 0 0 * NsU s 0 2 + wsU s 1 * NsU s 1 0 * NsU s 1 2 + wsU s 2 * NsU s 2 0 *
        NsU s 2 2 + wsU s 3 * NsU s 3 0 * NsU s 3 2 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_03 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s03 =
      wsU s 0 * NsU s 0 0 * NsU s 0 3 + wsU s 1 * NsU s 1 0 * NsU s 1 3 + wsU s 2 * NsU s 2 0 *
        NsU s 2 3 + wsU s 3 * NsU s 3 0 * NsU s 3 3 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_04 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s04 =
      wsU s 0 * NsU s 0 0 * NsU s 0 4 + wsU s 1 * NsU s 1 0 * NsU s 1 4 + wsU s 2 * NsU s 2 0 *
        NsU s 2 4 + wsU s 3 * NsU s 3 0 * NsU s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_11 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s11 =
      wsU s 0 * NsU s 0 1 * NsU s 0 1 + wsU s 1 * NsU s 1 1 * NsU s 1 1 + wsU s 2 * NsU s 2 1 *
        NsU s 2 1 + wsU s 3 * NsU s 3 1 * NsU s 3 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_12 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s12 =
      wsU s 0 * NsU s 0 1 * NsU s 0 2 + wsU s 1 * NsU s 1 1 * NsU s 1 2 + wsU s 2 * NsU s 2 1 *
        NsU s 2 2 + wsU s 3 * NsU s 3 1 * NsU s 3 2 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_13 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s13 =
      wsU s 0 * NsU s 0 1 * NsU s 0 3 + wsU s 1 * NsU s 1 1 * NsU s 1 3 + wsU s 2 * NsU s 2 1 *
        NsU s 2 3 + wsU s 3 * NsU s 3 1 * NsU s 3 3 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_14 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s14 =
      wsU s 0 * NsU s 0 1 * NsU s 0 4 + wsU s 1 * NsU s 1 1 * NsU s 1 4 + wsU s 2 * NsU s 2 1 *
        NsU s 2 4 + wsU s 3 * NsU s 3 1 * NsU s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_22 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s22 =
      wsU s 0 * NsU s 0 2 * NsU s 0 2 + wsU s 1 * NsU s 1 2 * NsU s 1 2 + wsU s 2 * NsU s 2 2 *
        NsU s 2 2 + wsU s 3 * NsU s 3 2 * NsU s 3 2 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_23 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s23 =
      wsU s 0 * NsU s 0 2 * NsU s 0 3 + wsU s 1 * NsU s 1 2 * NsU s 1 3 + wsU s 2 * NsU s 2 2 *
        NsU s 2 3 + wsU s 3 * NsU s 3 2 * NsU s 3 3 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_24 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s24 =
      wsU s 0 * NsU s 0 2 * NsU s 0 4 + wsU s 1 * NsU s 1 2 * NsU s 1 4 + wsU s 2 * NsU s 2 2 *
        NsU s 2 4 + wsU s 3 * NsU s 3 2 * NsU s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_33 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s33 =
      wsU s 0 * NsU s 0 3 * NsU s 0 3 + wsU s 1 * NsU s 1 3 * NsU s 1 3 + wsU s 2 * NsU s 2 3 *
        NsU s 2 3 + wsU s 3 * NsU s 3 3 * NsU s 3 3 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_34 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s34 =
      wsU s 0 * NsU s 0 3 * NsU s 0 4 + wsU s 1 * NsU s 1 3 * NsU s 1 4 + wsU s 2 * NsU s 2 3 *
        NsU s 2 4 + wsU s 3 * NsU s 3 3 * NsU s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_44 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).s44 =
      wsU s 0 * NsU s 0 4 * NsU s 0 4 + wsU s 1 * NsU s 1 4 * NsU s 1 4 + wsU s 2 * NsU s 2 4 *
        NsU s 2 4 + wsU s 3 * NsU s 3 4 * NsU s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wsU, NsU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem sU_isGram {s : ℝ} (hs : 0 ≤ s) : IsGram (certU5 (s + 6)).S := by
  refine ⟨4, wsU s, NsU s, wsU_nonneg hs, fun i j => ?_⟩
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
  · exact sU_00 hs
  · exact sU_01 hs
  · exact sU_02 hs
  · exact sU_03 hs
  · exact sU_04 hs
  · exact (sU_01 hs).trans (by ring)
  · exact sU_11 hs
  · exact sU_12 hs
  · exact sU_13 hs
  · exact sU_14 hs
  · exact (sU_02 hs).trans (by ring)
  · exact (sU_12 hs).trans (by ring)
  · exact sU_22 hs
  · exact sU_23 hs
  · exact sU_24 hs
  · exact (sU_03 hs).trans (by ring)
  · exact (sU_13 hs).trans (by ring)
  · exact (sU_23 hs).trans (by ring)
  · exact sU_33 hs
  · exact sU_34 hs
  · exact (sU_04 hs).trans (by ring)
  · exact (sU_14 hs).trans (by ring)
  · exact (sU_24 hs).trans (by ring)
  · exact (sU_34 hs).trans (by ring)
  · exact sU_44 hs

end AutoMath.RechtRe5
