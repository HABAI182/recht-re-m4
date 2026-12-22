module

public import AutoMath.RechtReL7Core.Certificate
public import AutoMath.RechtRe7.USdd0S0
public import AutoMath.RechtRe7.USdd0S1
public import AutoMath.RechtRe7.USdd0S2
public import AutoMath.RechtRe7.USdd0S11
public import AutoMath.RechtRe7.USdd0S3
public import AutoMath.RechtRe7.USdd0S21
public import AutoMath.RechtRe7.USdd0S111
public import AutoMath.RechtRe7.USdd1S0P0
public import AutoMath.RechtRe7.USdd1S0P1
public import AutoMath.RechtRe7.USdd1S0P2
public import AutoMath.RechtRe7.USdd1S0P3
public import AutoMath.RechtRe7.USdd1S0P4
public import AutoMath.RechtRe7.USdd1S1P0
public import AutoMath.RechtRe7.USdd1S1P1
public import AutoMath.RechtRe7.USdd1S1P2
public import AutoMath.RechtRe7.USdd1S1P3
public import AutoMath.RechtRe7.USdd1S2
public import AutoMath.RechtRe7.USdd1S11
public import AutoMath.RechtRe7.USdd1S3
public import AutoMath.RechtRe7.USdd1S21
public import AutoMath.RechtRe7.USdd1S111
public import AutoMath.RechtRe7.UStar0S23P0
public import AutoMath.RechtRe7.UStar0S23P1
public import AutoMath.RechtRe7.UStar0S32P0
public import AutoMath.RechtRe7.UStar0S32P1
public import AutoMath.RechtRe7.UStar0S33P0
public import AutoMath.RechtRe7.UStar0S33P1
public import AutoMath.RechtRe7.UStar0S33P2
public import AutoMath.RechtRe7.UStar0S33P3
public import AutoMath.RechtRe7.UStar0S33P4
public import AutoMath.RechtRe7.UStar0
public import AutoMath.RechtRe7.UStar1S13P0
public import AutoMath.RechtRe7.UStar1S13P1
public import AutoMath.RechtRe7.UStar1S22P0
public import AutoMath.RechtRe7.UStar1S22P1
public import AutoMath.RechtRe7.UStar1S23P0
public import AutoMath.RechtRe7.UStar1S23P1
public import AutoMath.RechtRe7.UStar1S23P2
public import AutoMath.RechtRe7.UStar1S23P3
public import AutoMath.RechtRe7.UStar1S23P4
public import AutoMath.RechtRe7.UStar1S31P0
public import AutoMath.RechtRe7.UStar1S31P1
public import AutoMath.RechtRe7.UStar1S32P0
public import AutoMath.RechtRe7.UStar1S32P1
public import AutoMath.RechtRe7.UStar1S32P2
public import AutoMath.RechtRe7.UStar1S32P3
public import AutoMath.RechtRe7.UStar1S32P4
public import AutoMath.RechtRe7.UStar1S33P0
public import AutoMath.RechtRe7.UStar1S33P1
public import AutoMath.RechtRe7.UStar1S33P2
public import AutoMath.RechtRe7.UStar1S33P3
public import AutoMath.RechtRe7.UStar1S33P4
public import AutoMath.RechtRe7.UStar1S33P5
public import AutoMath.RechtRe7.UStar1S33P6
public import AutoMath.RechtRe7.UStar1S33P7
public import AutoMath.RechtRe7.UStar1S33P8
public import AutoMath.RechtRe7.UStar1S33P9
public import AutoMath.RechtRe7.UStar1S33P10
public import AutoMath.RechtRe7.UStar1S33P11
public import AutoMath.RechtRe7.UStar1S33P12
public import AutoMath.RechtRe7.UStar1S33P13
public import AutoMath.RechtRe7.UStar1S33P14
public import AutoMath.RechtRe7.UStar1S33P15
public import AutoMath.RechtRe7.UStar1S33P16
public import AutoMath.RechtRe7.UStar1S33P17
public import AutoMath.RechtRe7.UStar1
public import AutoMath.RechtRe7.UWords

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The certificate, side U
-/

@[expose] public section

namespace AutoMath.RechtRe7.U

open AutoMath.RechtReL7Core

theorem all0_0 : ∀ r < 10, ∃ T, checkSDD 9 (coefMat r M0_0) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_0_0
  · exact sdd0_0_1
  · exact sdd0_0_2
  · exact sdd0_0_3
  · exact sdd0_0_4
  · exact sdd0_0_5
  · exact sdd0_0_6
  · exact sdd0_0_7
  · exact sdd0_0_8
  · exact sdd0_0_9

theorem form0_0 (n : ℕ) (hn : 9 ≤ n) :
    PosForm 9 (pval M0_0 ((n : ℝ) - 9)) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_0 all0_0 (by linarith)

theorem pos0_0 (n : ℕ) (hn : 9 ≤ n) : F0_0.Pos ((n : ℝ) - (9 : ℕ)) := by
  exact form0_0 n hn

theorem all0_1 : ∀ r < 10, ∃ T, checkSDD 14 (coefMat r M0_1) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_1_0
  · exact sdd0_1_1
  · exact sdd0_1_2
  · exact sdd0_1_3
  · exact sdd0_1_4
  · exact sdd0_1_5
  · exact sdd0_1_6
  · exact sdd0_1_7
  · exact sdd0_1_8
  · exact sdd0_1_9

theorem form0_1 (n : ℕ) (hn : 9 ≤ n) :
    PosForm 14 (pval M0_1 ((n : ℝ) - 9)) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_1 all0_1 (by linarith)

theorem pos0_1 (n : ℕ) (hn : 9 ≤ n) : F0_1.Pos ((n : ℝ) - (9 : ℕ)) := by
  exact form0_1 n hn

theorem all0_2 : ∀ r < 5, ∃ T, checkSDD 7 (coefMat r M0_2) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_2_0
  · exact sdd0_2_1
  · exact sdd0_2_2
  · exact sdd0_2_3
  · exact sdd0_2_4

theorem form0_2 (n : ℕ) (hn : 9 ≤ n) :
    PosForm 7 (pval M0_2 ((n : ℝ) - 9)) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_2 all0_2 (by linarith)

theorem pos0_2 (n : ℕ) (hn : 9 ≤ n) : F0_2.Pos ((n : ℝ) - (9 : ℕ)) := by
  exact form0_2 n hn

theorem all0_11 : ∀ r < 5, ∃ T, checkSDD 7 (coefMat r M0_11) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_11_0
  · exact sdd0_11_1
  · exact sdd0_11_2
  · exact sdd0_11_3
  · exact sdd0_11_4

theorem form0_11 (n : ℕ) (hn : 9 ≤ n) :
    PosForm 7 (pval M0_11 ((n : ℝ) - 9)) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_11 all0_11 (by linarith)

theorem pos0_11 (n : ℕ) (hn : 9 ≤ n) : F0_11.Pos ((n : ℝ) - (9 : ℕ)) := by
  exact form0_11 n hn

theorem all0_3 : ∀ r < 5, ∃ T, checkSDD 1 (coefMat r M0_3) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_3_0
  · exact sdd0_3_1
  · exact sdd0_3_2
  · exact sdd0_3_3
  · exact sdd0_3_4

theorem form0_3 (n : ℕ) (hn : 9 ≤ n) :
    PosForm 1 (pval M0_3 ((n : ℝ) - 9)) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_3 all0_3 (by linarith)

theorem pos0_3 (n : ℕ) (hn : 9 ≤ n) : F0_3.Pos ((n : ℝ) - (9 : ℕ)) := by
  exact form0_3 n hn

theorem all0_21 : ∀ r < 3, ∃ T, checkSDD 2 (coefMat r M0_21) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_21_0
  · exact sdd0_21_1
  · exact sdd0_21_2

theorem form0_21 (n : ℕ) (hn : 9 ≤ n) :
    PosForm 2 (pval M0_21 ((n : ℝ) - 9)) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_21 all0_21 (by linarith)

theorem pos0_21 (n : ℕ) (hn : 9 ≤ n) : F0_21.Pos ((n : ℝ) - (9 : ℕ)) := by
  exact form0_21 n hn

theorem all0_111 : ∀ r < 3, ∃ T, checkSDD 1 (coefMat r M0_111) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_111_0
  · exact sdd0_111_1
  · exact sdd0_111_2

theorem form0_111 (n : ℕ) (hn : 9 ≤ n) :
    PosForm 1 (pval M0_111 ((n : ℝ) - 9)) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_111 all0_111 (by linarith)

theorem pos0_111 (n : ℕ) (hn : 9 ≤ n) : F0_111.Pos ((n : ℝ) - (9 : ℕ)) := by
  exact form0_111 n hn

theorem all1_0 : ∀ r < 14, ∃ T, checkSDD 22 (coefMat r (shiftMat 1 (minorMat M1_0))) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_0_0
  · exact sdd1_0_1
  · exact sdd1_0_2
  · exact sdd1_0_3
  · exact sdd1_0_4
  · exact sdd1_0_5
  · exact sdd1_0_6
  · exact sdd1_0_7
  · exact sdd1_0_8
  · exact sdd1_0_9
  · exact sdd1_0_10
  · exact sdd1_0_11
  · exact sdd1_0_12
  · exact sdd1_0_13

theorem form1_0 (n : ℕ) (hn : 9 ≤ n) :
    PosForm 22 (pval (minorMat M1_0) ((n : ℝ) - 9)) := by
  rcases hn.eq_or_lt with rfl | h1
  · rw [show ((9 : ℕ) : ℝ) - 9 = 0 by norm_num]
    exact PosForm.of_point sdd1_0_pt
  · have h2 : (9 : ℝ) + 1 ≤ n := by exact_mod_cast h1
    refine PosForm.of_shift 1 (PosForm.of_sdd deg1_0 all1_0 ?_)
    push_cast
    linarith

theorem pos1_0 (n : ℕ) (hn : 9 ≤ n) : F1_0.Pos ((n : ℝ) - (9 : ℕ)) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_kernel ker1_0 (by push_cast; linarith) (form1_0 n hn)

theorem all1_1 : ∀ r < 13, ∃ T, checkSDD 28 (coefMat r M1_1) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_1_0
  · exact sdd1_1_1
  · exact sdd1_1_2
  · exact sdd1_1_3
  · exact sdd1_1_4
  · exact sdd1_1_5
  · exact sdd1_1_6
  · exact sdd1_1_7
  · exact sdd1_1_8
  · exact sdd1_1_9
  · exact sdd1_1_10
  · exact sdd1_1_11
  · exact sdd1_1_12

theorem form1_1 (n : ℕ) (hn : 9 ≤ n) :
    PosForm 28 (pval M1_1 ((n : ℝ) - 9)) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_1 all1_1 (by linarith)

theorem pos1_1 (n : ℕ) (hn : 9 ≤ n) : F1_1.Pos ((n : ℝ) - (9 : ℕ)) := by
  exact form1_1 n hn

theorem all1_2 : ∀ r < 10, ∃ T, checkSDD 10 (coefMat r M1_2) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_2_0
  · exact sdd1_2_1
  · exact sdd1_2_2
  · exact sdd1_2_3
  · exact sdd1_2_4
  · exact sdd1_2_5
  · exact sdd1_2_6
  · exact sdd1_2_7
  · exact sdd1_2_8
  · exact sdd1_2_9

theorem form1_2 (n : ℕ) (hn : 9 ≤ n) :
    PosForm 10 (pval M1_2 ((n : ℝ) - 9)) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_2 all1_2 (by linarith)

theorem pos1_2 (n : ℕ) (hn : 9 ≤ n) : F1_2.Pos ((n : ℝ) - (9 : ℕ)) := by
  exact form1_2 n hn

theorem all1_11 : ∀ r < 5, ∃ T, checkSDD 10 (coefMat r M1_11) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_11_0
  · exact sdd1_11_1
  · exact sdd1_11_2
  · exact sdd1_11_3
  · exact sdd1_11_4

theorem form1_11 (n : ℕ) (hn : 9 ≤ n) :
    PosForm 10 (pval M1_11 ((n : ℝ) - 9)) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_11 all1_11 (by linarith)

theorem pos1_11 (n : ℕ) (hn : 9 ≤ n) : F1_11.Pos ((n : ℝ) - (9 : ℕ)) := by
  exact form1_11 n hn

theorem all1_3 : ∀ r < 9, ∃ T, checkSDD 1 (coefMat r M1_3) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_3_0
  · exact sdd1_3_1
  · exact sdd1_3_2
  · exact sdd1_3_3
  · exact sdd1_3_4
  · exact sdd1_3_5
  · exact sdd1_3_6
  · exact sdd1_3_7
  · exact sdd1_3_8

theorem form1_3 (n : ℕ) (hn : 9 ≤ n) :
    PosForm 1 (pval M1_3 ((n : ℝ) - 9)) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_3 all1_3 (by linarith)

theorem pos1_3 (n : ℕ) (hn : 9 ≤ n) : F1_3.Pos ((n : ℝ) - (9 : ℕ)) := by
  exact form1_3 n hn

theorem all1_21 : ∀ r < 3, ∃ T, checkSDD 2 (coefMat r M1_21) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_21_0
  · exact sdd1_21_1
  · exact sdd1_21_2

theorem form1_21 (n : ℕ) (hn : 9 ≤ n) :
    PosForm 2 (pval M1_21 ((n : ℝ) - 9)) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_21 all1_21 (by linarith)

theorem pos1_21 (n : ℕ) (hn : 9 ≤ n) : F1_21.Pos ((n : ℝ) - (9 : ℕ)) := by
  exact form1_21 n hn

theorem all1_111 : ∀ r < 3, ∃ T, checkSDD 1 (coefMat r M1_111) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_111_0
  · exact sdd1_111_1
  · exact sdd1_111_2

theorem form1_111 (n : ℕ) (hn : 9 ≤ n) :
    PosForm 1 (pval M1_111 ((n : ℝ) - 9)) := by
  have h : (9 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_111 all1_111 (by linarith)

theorem pos1_111 (n : ℕ) (hn : 9 ≤ n) : F1_111.Pos ((n : ℝ) - (9 : ℕ)) := by
  exact form1_111 n hn

theorem star0 : StarOk t0 D0 fams0 9 0 3 := by
  intro i hi j hj
  interval_cases i <;> interval_cases j
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_00_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_01_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_02_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_03_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_10_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_11_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_12_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_13_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_20_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_21_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_22_0
  · refine all_of_chunks _ _ 50 2 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_23_0
    · exact star0_23_1
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_30_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_31_0
  · refine all_of_chunks _ _ 50 2 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_32_0
    · exact star0_32_1
  · refine all_of_chunks _ _ 50 5 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star0_33_0
    · exact star0_33_1
    · exact star0_33_2
    · exact star0_33_3
    · exact star0_33_4

theorem star1 : StarOk t1 D1 fams1 9 1 3 := by
  intro i hi j hj
  interval_cases i <;> interval_cases j
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_00_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_01_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_02_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_03_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_10_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_11_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_12_0
  · refine all_of_chunks _ _ 50 2 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_13_0
    · exact star1_13_1
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_20_0
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_21_0
  · refine all_of_chunks _ _ 50 2 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_22_0
    · exact star1_22_1
  · refine all_of_chunks _ _ 50 5 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_23_0
    · exact star1_23_1
    · exact star1_23_2
    · exact star1_23_3
    · exact star1_23_4
  · refine all_of_chunks _ _ 50 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_30_0
  · refine all_of_chunks _ _ 50 2 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_31_0
    · exact star1_31_1
  · refine all_of_chunks _ _ 50 5 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_32_0
    · exact star1_32_1
    · exact star1_32_2
    · exact star1_32_3
    · exact star1_32_4
  · refine all_of_chunks _ _ 50 18 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact star1_33_0
    · exact star1_33_1
    · exact star1_33_2
    · exact star1_33_3
    · exact star1_33_4
    · exact star1_33_5
    · exact star1_33_6
    · exact star1_33_7
    · exact star1_33_8
    · exact star1_33_9
    · exact star1_33_10
    · exact star1_33_11
    · exact star1_33_12
    · exact star1_33_13
    · exact star1_33_14
    · exact star1_33_15
    · exact star1_33_16
    · exact star1_33_17

theorem words : WordsOk t0 t1 3 7 Q R := by
  intro l hl
  interval_cases l
  · refine all_of_chunks _ _ 300 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact words0_0
  · refine all_of_chunks _ _ 300 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact words1_0
  · refine all_of_chunks _ _ 300 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact words2_0
  · refine all_of_chunks _ _ 300 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact words3_0
  · refine all_of_chunks _ _ 300 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact words4_0
  · refine all_of_chunks _ _ 300 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact words5_0
  · refine all_of_chunks _ _ 300 1 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact words6_0
  · refine all_of_chunks _ _ 300 3 (by decide +kernel) fun c hc => ?_
    interval_cases c
    · exact words7_0
    · exact words7_1
    · exact words7_2

theorem cert : SideCert 7 9 3 (-1) t0 t1 Q R D0 D1 fams0 fams1 where
  words := words
  star₀ := star0
  star₁ := star1
  posQ := by decide +kernel
  posD₀ := by decide +kernel
  posD₁ := by decide +kernel
  ratio := by decide +kernel
  fams₀ := by decide +kernel
  fams₁ := by decide +kernel
  pos₀ := by
    simp only [fams0, List.forall_mem_cons]
    exact ⟨pos0_0, pos0_1, pos0_2, pos0_11, pos0_3, pos0_21, pos0_111, by simp⟩
  pos₁ := by
    simp only [fams1, List.forall_mem_cons]
    exact ⟨pos1_0, pos1_1, pos1_2, pos1_11, pos1_3, pos1_21, pos1_111, by simp⟩

end AutoMath.RechtRe7.U
