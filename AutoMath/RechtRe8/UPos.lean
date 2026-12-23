module

public import AutoMath.RechtReL7Core.Family
public import AutoMath.RechtRe8.USdd0S0
public import AutoMath.RechtRe8.USdd0S1
public import AutoMath.RechtRe8.USdd0S2
public import AutoMath.RechtRe8.USdd0S11
public import AutoMath.RechtRe8.USdd0S3
public import AutoMath.RechtRe8.USdd0S21
public import AutoMath.RechtRe8.USdd0S111
public import AutoMath.RechtRe8.USdd0S4
public import AutoMath.RechtRe8.USdd0S31
public import AutoMath.RechtRe8.USdd0S22
public import AutoMath.RechtRe8.USdd0S211
public import AutoMath.RechtRe8.USdd0S1111
public import AutoMath.RechtRe8.USdd1S0P0
public import AutoMath.RechtRe8.USdd1S0P1
public import AutoMath.RechtRe8.USdd1S0P2
public import AutoMath.RechtRe8.USdd1S0P3
public import AutoMath.RechtRe8.USdd1S1P0
public import AutoMath.RechtRe8.USdd1S1P1
public import AutoMath.RechtRe8.USdd1S1P2
public import AutoMath.RechtRe8.USdd1S1P3
public import AutoMath.RechtRe8.USdd1S1P4
public import AutoMath.RechtRe8.USdd1S1P5
public import AutoMath.RechtRe8.USdd1S2P0
public import AutoMath.RechtRe8.USdd1S2P1
public import AutoMath.RechtRe8.USdd1S2P2
public import AutoMath.RechtRe8.USdd1S2P3
public import AutoMath.RechtRe8.USdd1S2P4
public import AutoMath.RechtRe8.USdd1S11P0
public import AutoMath.RechtRe8.USdd1S11P1
public import AutoMath.RechtRe8.USdd1S11P2
public import AutoMath.RechtRe8.USdd1S3
public import AutoMath.RechtRe8.USdd1S21
public import AutoMath.RechtRe8.USdd1S111
public import AutoMath.RechtRe8.USdd1S4
public import AutoMath.RechtRe8.USdd1S31
public import AutoMath.RechtRe8.USdd1S22
public import AutoMath.RechtRe8.USdd1S211
public import AutoMath.RechtRe8.USdd1S1111

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Positivity of the matrices, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core

theorem all0_0 : ∀ r < 12, ∃ T, checkSDD 5 (coefMat r M0_0) T = true := by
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
  · exact sdd0_0_10
  · exact sdd0_0_11

theorem form0_0 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 5 (pval M0_0 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_0 all0_0 (by linarith)

theorem pos0_0 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 5 (pval M0_0 ((n : ℝ) - (11 : ℕ))) := by
  exact form0_0 n hn

theorem all0_1 : ∀ r < 12, ∃ T, checkSDD 10 (coefMat r M0_1) T = true := by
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
  · exact sdd0_1_10
  · exact sdd0_1_11

theorem form0_1 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 10 (pval M0_1 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_1 all0_1 (by linarith)

theorem pos0_1 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 10 (pval M0_1 ((n : ℝ) - (11 : ℕ))) := by
  exact form0_1 n hn

theorem all0_2 : ∀ r < 6, ∃ T, checkSDD 10 (coefMat r M0_2) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_2_0
  · exact sdd0_2_1
  · exact sdd0_2_2
  · exact sdd0_2_3
  · exact sdd0_2_4
  · exact sdd0_2_5

theorem form0_2 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 10 (pval M0_2 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_2 all0_2 (by linarith)

theorem pos0_2 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 10 (pval M0_2 ((n : ℝ) - (11 : ℕ))) := by
  exact form0_2 n hn

theorem all0_11 : ∀ r < 5, ∃ T, checkSDD 10 (coefMat r M0_11) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_11_0
  · exact sdd0_11_1
  · exact sdd0_11_2
  · exact sdd0_11_3
  · exact sdd0_11_4

theorem form0_11 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 10 (pval M0_11 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_11 all0_11 (by linarith)

theorem pos0_11 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 10 (pval M0_11 ((n : ℝ) - (11 : ℕ))) := by
  exact form0_11 n hn

theorem all0_3 : ∀ r < 4, ∃ T, checkSDD 5 (coefMat r M0_3) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_3_0
  · exact sdd0_3_1
  · exact sdd0_3_2
  · exact sdd0_3_3

theorem form0_3 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 5 (pval M0_3 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_3 all0_3 (by linarith)

theorem pos0_3 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 5 (pval M0_3 ((n : ℝ) - (11 : ℕ))) := by
  exact form0_3 n hn

theorem all0_21 : ∀ r < 5, ∃ T, checkSDD 10 (coefMat r M0_21) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_21_0
  · exact sdd0_21_1
  · exact sdd0_21_2
  · exact sdd0_21_3
  · exact sdd0_21_4

theorem form0_21 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 10 (pval M0_21 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_21 all0_21 (by linarith)

theorem pos0_21 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 10 (pval M0_21 ((n : ℝ) - (11 : ℕ))) := by
  exact form0_21 n hn

theorem all0_111 : ∀ r < 4, ∃ T, checkSDD 5 (coefMat r M0_111) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_111_0
  · exact sdd0_111_1
  · exact sdd0_111_2
  · exact sdd0_111_3

theorem form0_111 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 5 (pval M0_111 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_111 all0_111 (by linarith)

theorem pos0_111 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 5 (pval M0_111 ((n : ℝ) - (11 : ℕ))) := by
  exact form0_111 n hn

theorem all0_4 : ∀ r < 2, ∃ T, checkSDD 1 (coefMat r M0_4) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_4_0
  · exact sdd0_4_1

theorem form0_4 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 1 (pval M0_4 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_4 all0_4 (by linarith)

theorem pos0_4 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 1 (pval M0_4 ((n : ℝ) - (11 : ℕ))) := by
  exact form0_4 n hn

theorem all0_31 : ∀ r < 2, ∃ T, checkSDD 3 (coefMat r M0_31) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_31_0
  · exact sdd0_31_1

theorem form0_31 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 3 (pval M0_31 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_31 all0_31 (by linarith)

theorem pos0_31 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 3 (pval M0_31 ((n : ℝ) - (11 : ℕ))) := by
  exact form0_31 n hn

theorem all0_22 : ∀ r < 2, ∃ T, checkSDD 2 (coefMat r M0_22) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_22_0
  · exact sdd0_22_1

theorem form0_22 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 2 (pval M0_22 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_22 all0_22 (by linarith)

theorem pos0_22 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 2 (pval M0_22 ((n : ℝ) - (11 : ℕ))) := by
  exact form0_22 n hn

theorem all0_211 : ∀ r < 2, ∃ T, checkSDD 3 (coefMat r M0_211) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_211_0
  · exact sdd0_211_1

theorem form0_211 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 3 (pval M0_211 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_211 all0_211 (by linarith)

theorem pos0_211 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 3 (pval M0_211 ((n : ℝ) - (11 : ℕ))) := by
  exact form0_211 n hn

theorem all0_1111 : ∀ r < 2, ∃ T, checkSDD 1 (coefMat r M0_1111) T = true := by
  intro r hr
  interval_cases r
  · exact sdd0_1111_0
  · exact sdd0_1111_1

theorem form0_1111 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 1 (pval M0_1111 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg0_1111 all0_1111 (by linarith)

theorem pos0_1111 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 1 (pval M0_1111 ((n : ℝ) - (11 : ℕ))) := by
  exact form0_1111 n hn

theorem all1_0 : ∀ r < 16, ∃ T, checkSDD 14 (coefMat r (shiftMat 4 (minorMat M1_0))) T = true := by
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
  · exact sdd1_0_14
  · exact sdd1_0_15

theorem form1_0 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 14 (pval (minorMat M1_0) ((n : ℝ) - 11)) := by
  obtain rfl | rfl | rfl | rfl | hn : n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ 15 ≤ n := by omega
  · rw [show ((11 : ℕ) : ℝ) - 11 = 0 by norm_num]
    exact PosForm.of_point sdd1_0_pt0
  · refine PosForm.of_shift 1 ?_
    rw [show ((12 : ℕ) : ℝ) - 11 - (1 : ℤ) = 0 by norm_num]
    exact PosForm.of_point sdd1_0_pt1
  · refine PosForm.of_shift 2 ?_
    rw [show ((13 : ℕ) : ℝ) - 11 - (2 : ℤ) = 0 by norm_num]
    exact PosForm.of_point sdd1_0_pt2
  · refine PosForm.of_shift 3 ?_
    rw [show ((14 : ℕ) : ℝ) - 11 - (3 : ℤ) = 0 by norm_num]
    exact PosForm.of_point sdd1_0_pt3
  · have h : (15 : ℝ) ≤ n := by exact_mod_cast hn
    refine PosForm.of_shift 4 (PosForm.of_sdd deg1_0 all1_0 ?_)
    push_cast
    linarith

theorem pos1_0 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 15 (pval M1_0 ((n : ℝ) - (11 : ℕ))) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_kernel ker1_0 (by push_cast; linarith) (form1_0 n hn)

theorem all1_1 : ∀ r < 15, ∃ T, checkSDD 30 (coefMat r M1_1) T = true := by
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
  · exact sdd1_1_13
  · exact sdd1_1_14

theorem form1_1 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 30 (pval M1_1 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_1 all1_1 (by linarith)

theorem pos1_1 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 30 (pval M1_1 ((n : ℝ) - (11 : ℕ))) := by
  exact form1_1 n hn

theorem all1_2 : ∀ r < 14, ∃ T, checkSDD 25 (coefMat r M1_2) T = true := by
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
  · exact sdd1_2_10
  · exact sdd1_2_11
  · exact sdd1_2_12
  · exact sdd1_2_13

theorem form1_2 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 25 (pval M1_2 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_2 all1_2 (by linarith)

theorem pos1_2 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 25 (pval M1_2 ((n : ℝ) - (11 : ℕ))) := by
  exact form1_2 n hn

theorem all1_11 : ∀ r < 8, ∃ T, checkSDD 25 (coefMat r M1_11) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_11_0
  · exact sdd1_11_1
  · exact sdd1_11_2
  · exact sdd1_11_3
  · exact sdd1_11_4
  · exact sdd1_11_5
  · exact sdd1_11_6
  · exact sdd1_11_7

theorem form1_11 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 25 (pval M1_11 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_11 all1_11 (by linarith)

theorem pos1_11 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 25 (pval M1_11 ((n : ℝ) - (11 : ℕ))) := by
  exact form1_11 n hn

theorem all1_3 : ∀ r < 9, ∃ T, checkSDD 9 (coefMat r M1_3) T = true := by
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

theorem form1_3 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 9 (pval M1_3 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_3 all1_3 (by linarith)

theorem pos1_3 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 9 (pval M1_3 ((n : ℝ) - (11 : ℕ))) := by
  exact form1_3 n hn

theorem all1_21 : ∀ r < 5, ∃ T, checkSDD 18 (coefMat r M1_21) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_21_0
  · exact sdd1_21_1
  · exact sdd1_21_2
  · exact sdd1_21_3
  · exact sdd1_21_4

theorem form1_21 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 18 (pval M1_21 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_21 all1_21 (by linarith)

theorem pos1_21 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 18 (pval M1_21 ((n : ℝ) - (11 : ℕ))) := by
  exact form1_21 n hn

theorem all1_111 : ∀ r < 4, ∃ T, checkSDD 9 (coefMat r M1_111) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_111_0
  · exact sdd1_111_1
  · exact sdd1_111_2
  · exact sdd1_111_3

theorem form1_111 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 9 (pval M1_111 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_111 all1_111 (by linarith)

theorem pos1_111 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 9 (pval M1_111 ((n : ℝ) - (11 : ℕ))) := by
  exact form1_111 n hn

theorem all1_4 : ∀ r < 2, ∃ T, checkSDD 1 (coefMat r M1_4) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_4_0
  · exact sdd1_4_1

theorem form1_4 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 1 (pval M1_4 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_4 all1_4 (by linarith)

theorem pos1_4 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 1 (pval M1_4 ((n : ℝ) - (11 : ℕ))) := by
  exact form1_4 n hn

theorem all1_31 : ∀ r < 2, ∃ T, checkSDD 3 (coefMat r M1_31) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_31_0
  · exact sdd1_31_1

theorem form1_31 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 3 (pval M1_31 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_31 all1_31 (by linarith)

theorem pos1_31 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 3 (pval M1_31 ((n : ℝ) - (11 : ℕ))) := by
  exact form1_31 n hn

theorem all1_22 : ∀ r < 2, ∃ T, checkSDD 2 (coefMat r M1_22) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_22_0
  · exact sdd1_22_1

theorem form1_22 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 2 (pval M1_22 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_22 all1_22 (by linarith)

theorem pos1_22 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 2 (pval M1_22 ((n : ℝ) - (11 : ℕ))) := by
  exact form1_22 n hn

theorem all1_211 : ∀ r < 2, ∃ T, checkSDD 3 (coefMat r M1_211) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_211_0
  · exact sdd1_211_1

theorem form1_211 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 3 (pval M1_211 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_211 all1_211 (by linarith)

theorem pos1_211 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 3 (pval M1_211 ((n : ℝ) - (11 : ℕ))) := by
  exact form1_211 n hn

theorem all1_1111 : ∀ r < 2, ∃ T, checkSDD 1 (coefMat r M1_1111) T = true := by
  intro r hr
  interval_cases r
  · exact sdd1_1111_0
  · exact sdd1_1111_1

theorem form1_1111 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 1 (pval M1_1111 ((n : ℝ) - 11)) := by
  have h : (11 : ℝ) ≤ n := by exact_mod_cast hn
  exact PosForm.of_sdd deg1_1111 all1_1111 (by linarith)

theorem pos1_1111 (n : ℕ) (hn : 11 ≤ n) :
    PosForm 1 (pval M1_1111 ((n : ℝ) - (11 : ℕ))) := by
  exact form1_1111 n hn

end AutoMath.RechtRe8.U
