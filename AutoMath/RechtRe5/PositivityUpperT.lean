module

public import AutoMath.RechtRe4.Positivity
public import AutoMath.RechtRe5.Certificate

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Positivity of the Gram matrices: upper bound, trivial blocks

With `n = s + 6`, each Gram matrix is an explicit sum of rank-one matrices whose weights are
rational functions of `s` that are nonnegative for `0 ≤ s`.
-/

@[expose] public section

namespace AutoMath.RechtRe5

open RechtRe4 (IsGram)

/-- The weights of the factorization of the block `g` of `certU5`. -/
noncomputable def wgU (s : ℝ) : Fin 2 → ℝ :=
    ![1 / (4 * (s + 2) * (s + 3) * (s + 4) * (s + 5) * (s + 6) ^ 4), (11 * s ^ 6 + 210 * s ^ 5 +
      1591 * s ^ 4 + 6116 * s ^ 3 + 12484 * s ^ 2 + 12528 * s + 4464) / (4 * (s + 2) * (s + 3) *
      (s + 4) * (s + 5) * (s + 6) ^ 2)]

/-- The factors of the block `g` of `certU5`. -/
def NgU (s : ℝ) : Fin 2 → Fin 2 → ℝ :=
    ![![2 * s ^ 4 + 28 * s ^ 3 + 142 * s ^ 2 + 308 * s + 240, s ^ 4 + 13 * s ^ 3 + 64 * s ^ 2 +
      168 * s + 216], ![0, 1]]

theorem wgU_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 2) : 0 ≤ wgU s r := by
  fin_cases r <;>
    simp only [wgU, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem gU_00 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).g00 =
      wgU s 0 * NgU s 0 0 * NgU s 0 0 + wgU s 1 * NgU s 1 0 * NgU s 1 0 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wgU, NgU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem gU_01 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).g01 =
      wgU s 0 * NgU s 0 0 * NgU s 0 1 + wgU s 1 * NgU s 1 0 * NgU s 1 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wgU, NgU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem gU_11 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).g11 =
      wgU s 0 * NgU s 0 1 * NgU s 0 1 + wgU s 1 * NgU s 1 1 * NgU s 1 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wgU, NgU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem gU_isGram {s : ℝ} (hs : 0 ≤ s) : IsGram (certU5 (s + 6)).G := by
  refine ⟨2, wgU s, NgU s, wgU_nonneg hs, fun i j => ?_⟩
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact gU_00 hs
  · exact gU_01 hs
  · exact (gU_01 hs).trans (by ring)
  · exact gU_11 hs

/-- The weights of the factorization of the block `h` of `certU5`. -/
noncomputable def whU (s : ℝ) : Fin 2 → ℝ :=
    ![1 / (4 * (s + 6) ^ 7 * (4 * s ^ 2 + 11 * s + 18)), (151 * s ^ 10 + 7464 * s ^ 9 + 159416 *
      s ^ 8 + 1939664 * s ^ 7 + 14889224 * s ^ 6 + 75335796 * s ^ 5 + 254742896 * s ^ 4 +
      570517104 * s ^ 3 + 813622032 * s ^ 2 + 660285648 * s + 209329596) / (4 * (s + 6) ^ 7 * (4
      * s ^ 2 + 11 * s + 18))]

/-- The factors of the block `h` of `certU5`. -/
def NhU (s : ℝ) : Fin 2 → Fin 2 → ℝ :=
    ![![8 * s ^ 5 + 166 * s ^ 4 + 1296 * s ^ 3 + 4752 * s ^ 2 + 8640 * s + 7776, -5 * s ^ 5 -
      110 * s ^ 4 - 852 * s ^ 3 - 2696 * s ^ 2 - 2508 * s + 1422], ![0, 1]]

theorem whU_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 2) : 0 ≤ whU s r := by
  fin_cases r <;>
    simp only [whU, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem hU_00 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).h00 =
      whU s 0 * NhU s 0 0 * NhU s 0 0 + whU s 1 * NhU s 1 0 * NhU s 1 0 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, whU, NhU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem hU_01 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).h01 =
      whU s 0 * NhU s 0 0 * NhU s 0 1 + whU s 1 * NhU s 1 0 * NhU s 1 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, whU, NhU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem hU_11 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).h11 =
      whU s 0 * NhU s 0 1 * NhU s 0 1 + whU s 1 * NhU s 1 1 * NhU s 1 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, whU, NhU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem hU_isGram {s : ℝ} (hs : 0 ≤ s) : IsGram (certU5 (s + 6)).H := by
  refine ⟨2, whU s, NhU s, whU_nonneg hs, fun i j => ?_⟩
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact hU_00 hs
  · exact hU_01 hs
  · exact (hU_01 hs).trans (by ring)
  · exact hU_11 hs

/-- The weights of the factorization of the block `t` of `certU5`. -/
noncomputable def wtU (s : ℝ) : Fin 4 → ℝ :=
    ![1 / (4 * (s + 2) * (s + 3) ^ 3 * (s + 4) ^ 3 * (s + 5) * (s + 6) ^ 3), 1 / (4 * (s + 2) *
      (s + 3) ^ 3 * (s + 4) ^ 3 * (s + 5) ^ 4 * (s + 6) ^ 5 * (3 * s ^ 2 + 14 * s + 12) * (9 * s
      ^ 3 + 79 * s ^ 2 + 230 * s + 228)), 1 / (4 * (s + 2) * (s + 3) * (s + 4) * (s + 5) ^ 4 *
      (s + 6) ^ 5 * (3 * s ^ 2 + 14 * s + 12) * (s ^ 3 + 7 * s ^ 2 + 22 * s + 36) * (5 * s ^ 3 +
      51 * s ^ 2 + 142 * s + 84) * (9 * s ^ 3 + 79 * s ^ 2 + 230 * s + 228)), (57 * s ^ 18 +
      4225 * s ^ 17 + 140147 * s ^ 16 + 2789063 * s ^ 15 + 37549044 * s ^ 14 + 365169780 * s ^
      13 + 2674931820 * s ^ 12 + 15205181100 * s ^ 11 + 68618400044 * s ^ 10 + 250168054336 * s
      ^ 9 + 745370207444 * s ^ 8 + 1823086738052 * s ^ 7 + 3649744867452 * s ^ 6 + 5914992178908
      * s ^ 5 + 7569197100720 * s ^ 4 + 7237957400208 * s ^ 3 + 4619649018816 * s ^ 2 +
      1577014743744 * s + 175876510464) / (4 * (s + 2) * (s + 3) ^ 2 * (s + 4) ^ 2 * (s + 5) ^ 3
      * (s + 6) ^ 5 * (s ^ 3 + 7 * s ^ 2 + 22 * s + 36) * (5 * s ^ 3 + 51 * s ^ 2 + 142 * s +
      84))]

/-- The factors of the block `t` of `certU5`. -/
def NtU (s : ℝ) : Fin 4 → Fin 5 → ℝ :=
    ![![2 * s ^ 6 + 42 * s ^ 5 + 362 * s ^ 4 + 1638 * s ^ 3 + 4100 * s ^ 2 + 5376 * s + 2880, -s
      ^ 6 - 20 * s ^ 5 - 167 * s ^ 4 - 772 * s ^ 3 - 2160 * s ^ 2 - 3528 * s - 2592, s ^ 6 + 20
      * s ^ 5 + 167 * s ^ 4 + 772 * s ^ 3 + 2160 * s ^ 2 + 3528 * s + 2592, -6 * s ^ 6 - 157 * s
      ^ 5 - 1603 * s ^ 4 - 8070 * s ^ 3 - 20760 * s ^ 2 - 25488 * s - 12096, -s ^ 6 - 21 * s ^ 5
      - 150 * s ^ 4 - 394 * s ^ 3 - 102 * s ^ 2 + 792 * s + 1080], ![0, -13 * s ^ 11 - 554 * s ^
      10 - 10572 * s ^ 9 - 119170 * s ^ 8 - 880975 * s ^ 7 - 4480548 * s ^ 6 - 15977512 * s ^ 5
      - 39877824 * s ^ 4 - 68082624 * s ^ 3 - 75380544 * s ^ 2 - 48320064 * s - 13374720, 27 * s
      ^ 11 + 1146 * s ^ 10 + 21800 * s ^ 9 + 245186 * s ^ 8 + 1810365 * s ^ 7 + 9206788 * s ^ 6
      + 32874448 * s ^ 5 + 82307088 * s ^ 4 + 141336000 * s ^ 3 + 158084352 * s ^ 2 + 103187520
      * s + 29548800, 8 * s ^ 11 + 297 * s ^ 10 + 4753 * s ^ 9 + 43093 * s ^ 8 + 246059 * s ^ 7
      + 947922 * s ^ 6 + 2705368 * s ^ 5 + 6601436 * s ^ 4 + 14640840 * s ^ 3 + 25263072 * s ^ 2
      + 26611200 * s + 12275712, 13 * s ^ 11 + 545 * s ^ 10 + 10273 * s ^ 9 + 114957 * s ^ 8 +
      847888 * s ^ 7 + 4318422 * s ^ 6 + 15432402 * s ^ 5 + 38433472 * s ^ 4 + 64707156 * s ^ 3
      + 69070824 * s ^ 2 + 40972608 * s + 9605952], ![0, 10 * s ^ 12 + 432 * s ^ 11 + 8440 * s ^
      10 + 98828 * s ^ 9 + 774766 * s ^ 8 + 4298564 * s ^ 7 + 17361648 * s ^ 6 + 51524000 * s ^
      5 + 111386304 * s ^ 4 + 170164224 * s ^ 3 + 172513152 * s ^ 2 + 102373632 * s + 26127360,
      0, -29 * s ^ 12 - 1142 * s ^ 11 - 20553 * s ^ 10 - 226400 * s ^ 9 - 1729716 * s ^ 8 -
      9805150 * s ^ 7 - 42383912 * s ^ 6 - 138331414 * s ^ 5 - 327354176 * s ^ 4 - 526650552 * s
      ^ 3 - 525029472 * s ^ 2 - 280114848 * s - 60103296, -10 * s ^ 12 - 423 * s ^ 11 - 8198 * s
      ^ 10 - 96123 * s ^ 9 - 756842 * s ^ 8 - 4190076 * s ^ 7 - 16587578 * s ^ 6 - 46959664 * s
      ^ 5 - 94360234 * s ^ 4 - 133686936 * s ^ 3 - 132100200 * s ^ 2 - 84022272 * s - 24165216],
      ![0, 0, 0, s + 4, -1]]

theorem wtU_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 4) : 0 ≤ wtU s r := by
  fin_cases r <;>
    simp only [wtU, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem tU_00 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t00 =
      wtU s 0 * NtU s 0 0 * NtU s 0 0 + wtU s 1 * NtU s 1 0 * NtU s 1 0 + wtU s 2 * NtU s 2 0 *
        NtU s 2 0 + wtU s 3 * NtU s 3 0 * NtU s 3 0 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_01 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t01 =
      wtU s 0 * NtU s 0 0 * NtU s 0 1 + wtU s 1 * NtU s 1 0 * NtU s 1 1 + wtU s 2 * NtU s 2 0 *
        NtU s 2 1 + wtU s 3 * NtU s 3 0 * NtU s 3 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_02 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t02 =
      wtU s 0 * NtU s 0 0 * NtU s 0 2 + wtU s 1 * NtU s 1 0 * NtU s 1 2 + wtU s 2 * NtU s 2 0 *
        NtU s 2 2 + wtU s 3 * NtU s 3 0 * NtU s 3 2 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_03 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t03 =
      wtU s 0 * NtU s 0 0 * NtU s 0 3 + wtU s 1 * NtU s 1 0 * NtU s 1 3 + wtU s 2 * NtU s 2 0 *
        NtU s 2 3 + wtU s 3 * NtU s 3 0 * NtU s 3 3 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_04 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t04 =
      wtU s 0 * NtU s 0 0 * NtU s 0 4 + wtU s 1 * NtU s 1 0 * NtU s 1 4 + wtU s 2 * NtU s 2 0 *
        NtU s 2 4 + wtU s 3 * NtU s 3 0 * NtU s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_11 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t11 =
      wtU s 0 * NtU s 0 1 * NtU s 0 1 + wtU s 1 * NtU s 1 1 * NtU s 1 1 + wtU s 2 * NtU s 2 1 *
        NtU s 2 1 + wtU s 3 * NtU s 3 1 * NtU s 3 1 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_12 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t12 =
      wtU s 0 * NtU s 0 1 * NtU s 0 2 + wtU s 1 * NtU s 1 1 * NtU s 1 2 + wtU s 2 * NtU s 2 1 *
        NtU s 2 2 + wtU s 3 * NtU s 3 1 * NtU s 3 2 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_13 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t13 =
      wtU s 0 * NtU s 0 1 * NtU s 0 3 + wtU s 1 * NtU s 1 1 * NtU s 1 3 + wtU s 2 * NtU s 2 1 *
        NtU s 2 3 + wtU s 3 * NtU s 3 1 * NtU s 3 3 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_14 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t14 =
      wtU s 0 * NtU s 0 1 * NtU s 0 4 + wtU s 1 * NtU s 1 1 * NtU s 1 4 + wtU s 2 * NtU s 2 1 *
        NtU s 2 4 + wtU s 3 * NtU s 3 1 * NtU s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_22 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t22 =
      wtU s 0 * NtU s 0 2 * NtU s 0 2 + wtU s 1 * NtU s 1 2 * NtU s 1 2 + wtU s 2 * NtU s 2 2 *
        NtU s 2 2 + wtU s 3 * NtU s 3 2 * NtU s 3 2 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_23 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t23 =
      wtU s 0 * NtU s 0 2 * NtU s 0 3 + wtU s 1 * NtU s 1 2 * NtU s 1 3 + wtU s 2 * NtU s 2 2 *
        NtU s 2 3 + wtU s 3 * NtU s 3 2 * NtU s 3 3 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_24 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t24 =
      wtU s 0 * NtU s 0 2 * NtU s 0 4 + wtU s 1 * NtU s 1 2 * NtU s 1 4 + wtU s 2 * NtU s 2 2 *
        NtU s 2 4 + wtU s 3 * NtU s 3 2 * NtU s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_33 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t33 =
      wtU s 0 * NtU s 0 3 * NtU s 0 3 + wtU s 1 * NtU s 1 3 * NtU s 1 3 + wtU s 2 * NtU s 2 3 *
        NtU s 2 3 + wtU s 3 * NtU s 3 3 * NtU s 3 3 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_34 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t34 =
      wtU s 0 * NtU s 0 3 * NtU s 0 4 + wtU s 1 * NtU s 1 3 * NtU s 1 4 + wtU s 2 * NtU s 2 3 *
        NtU s 2 4 + wtU s 3 * NtU s 3 3 * NtU s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_44 {s : ℝ} (hs : 0 ≤ s) :
    (certU5 (s + 6)).t44 =
      wtU s 0 * NtU s 0 4 * NtU s 0 4 + wtU s 1 * NtU s 1 4 * NtU s 1 4 + wtU s 2 * NtU s 2 4 *
        NtU s 2 4 + wtU s 3 * NtU s 3 4 * NtU s 3 4 := by
  have h1 : s + 6 - 1 = s + 5 := by ring
  have h2 : s + 6 - 2 = s + 4 := by ring
  have h3 : s + 6 - 3 = s + 3 := by ring
  have h4 : s + 6 - 4 = s + 2 := by ring
  simp only [certU5, wtU, NtU, Matrix.cons_val, h1, h2, h3, h4]
  field_simp
  ring

theorem tU_isGram {s : ℝ} (hs : 0 ≤ s) : IsGram (certU5 (s + 6)).T := by
  refine ⟨4, wtU s, NtU s, wtU_nonneg hs, fun i j => ?_⟩
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one]
  · exact tU_00 hs
  · exact tU_01 hs
  · exact tU_02 hs
  · exact tU_03 hs
  · exact tU_04 hs
  · exact (tU_01 hs).trans (by ring)
  · exact tU_11 hs
  · exact tU_12 hs
  · exact tU_13 hs
  · exact tU_14 hs
  · exact (tU_02 hs).trans (by ring)
  · exact (tU_12 hs).trans (by ring)
  · exact tU_22 hs
  · exact tU_23 hs
  · exact tU_24 hs
  · exact (tU_03 hs).trans (by ring)
  · exact (tU_13 hs).trans (by ring)
  · exact (tU_23 hs).trans (by ring)
  · exact tU_33 hs
  · exact tU_34 hs
  · exact (tU_04 hs).trans (by ring)
  · exact (tU_14 hs).trans (by ring)
  · exact (tU_24 hs).trans (by ring)
  · exact (tU_34 hs).trans (by ring)
  · exact tU_44 hs

end AutoMath.RechtRe5
