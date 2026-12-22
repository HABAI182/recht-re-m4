module

public import Mathlib.Analysis.Matrix.PosDef
public import AutoMath.RechtRe4.Certificate

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Positivity of the Gram matrices

With `n = s + 4`, each Gram matrix is an explicit sum of rank-one matrices whose weights are
rational functions of `s` that are nonnegative for `0 ≤ s`.
-/

@[expose] public section

open Finset
open scoped ComplexOrder

namespace AutoMath.RechtRe4

variable {m d r : ℕ}

theorem posSemidef_of_factor (G : Fin m → Fin m → ℝ) (w : Fin r → ℝ) (N : Fin r → Fin m → ℝ)
    (hw : ∀ k, 0 ≤ w k) (h : ∀ i j, G i j = ∑ k, w k * N k i * N k j)
    (M : Matrix (Fin d) (Fin d) ℂ) (hM : M.PosSemidef) (u v : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (huv : ∀ i, u i = (v i).conjTranspose) :
    (∑ i, ∑ j, G i j • (u i * M * v j)).PosSemidef := by
  have key : ∑ i, ∑ j, G i j • (u i * M * v j) =
      ∑ k, w k • ((∑ i, N k i • v i).conjTranspose * M * ∑ j, N k j • v j) := by
    have e : ∀ k, w k • ((∑ i, N k i • v i).conjTranspose * M * ∑ j, N k j • v j) =
        ∑ i, ∑ j, (w k * N k i * N k j) • (u i * M * v j) := by
      intro k
      simp only [huv, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_trivial, sum_mul,
        mul_sum, smul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      congr 1
      ring
    simp only [e, h, sum_smul]
    rw [sum_comm (s := (univ : Finset (Fin r)))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
  rw [key]
  exact Matrix.posSemidef_sum _ fun k _ => (hM.conjTranspose_mul_mul_same _).smul (hw k)

/-- `G` is a nonnegative combination of rank-one real symmetric matrices. -/
def IsGram (G : Fin m → Fin m → ℝ) : Prop :=
  ∃ (r : ℕ) (w : Fin r → ℝ) (N : Fin r → Fin m → ℝ), (∀ k, 0 ≤ w k) ∧
    ∀ i j, G i j = ∑ k, w k * N k i * N k j

/-- The positivity conditions on a certificate. -/
structure Cert.Nonneg (c : Cert) : Prop where
  G : IsGram c.G
  H : IsGram c.H
  T : IsGram c.T
  S : IsGram c.S
  r0 : 0 ≤ c.r0
  r1 : 0 ≤ c.r1

/-- The weights of the factorization of the block `g` of `certU`. -/
noncomputable def wgU (s : ℝ) : Fin 2 → ℝ :=
    ![1 / (4 * (s + 4) ^ 3 * (2 * s + 1)), (s ^ 2 + 4 * s + 1) * (7 * s ^ 2 + 20 * s + 15) /
      (4 * (s + 4) ^ 3 * (2 * s + 1))]

/-- The factors of the block `g` of `certU`. -/
def NgU (s : ℝ) : Fin 2 → Fin 2 → ℝ :=
    ![![s ^ 2 + 2 * s + 3, 4 * s ^ 2 + 18 * s + 8], ![1, 0]]

theorem wgU_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 2) : 0 ≤ wgU s r := by
  fin_cases r <;>
    simp only [wgU, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem gU_00 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).g00 =
      wgU s 0 * NgU s 0 0 * NgU s 0 0 + wgU s 1 * NgU s 1 0 * NgU s 1 0 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wgU, NgU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem gU_01 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).g01 =
      wgU s 0 * NgU s 0 0 * NgU s 0 1 + wgU s 1 * NgU s 1 0 * NgU s 1 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wgU, NgU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem gU_11 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).g11 =
      wgU s 0 * NgU s 0 1 * NgU s 0 1 + wgU s 1 * NgU s 1 1 * NgU s 1 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wgU, NgU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

/-- The weights of the factorization of the block `h` of `certU`. -/
noncomputable def whU (s : ℝ) : Fin 2 → ℝ :=
    ![1 / (4 * (s + 4) ^ 6 * (3 * s + 1)), (71 * s ^ 8 + 1674 * s ^ 7 + 17203 * s ^ 6 + 100720
      * s ^ 5 + 366096 * s ^ 4 + 835840 * s ^ 3 + 1137612 * s ^ 2 + 785968 * s + 162416) / (4
      * (s + 4) ^ 6 * (3 * s + 1))]

/-- The factors of the block `h` of `certU`. -/
def NhU (s : ℝ) : Fin 2 → Fin 2 → ℝ :=
    ![![6 * s ^ 4 + 74 * s ^ 3 + 312 * s ^ 2 + 480 * s + 128, s ^ 4 + 15 * s ^ 3 + 62 * s ^ 2
      + 82 * s + 20], ![0, 1]]

theorem whU_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 2) : 0 ≤ whU s r := by
  fin_cases r <;>
    simp only [whU, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem hU_00 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).h00 =
      whU s 0 * NhU s 0 0 * NhU s 0 0 + whU s 1 * NhU s 1 0 * NhU s 1 0 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, whU, NhU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem hU_01 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).h01 =
      whU s 0 * NhU s 0 0 * NhU s 0 1 + whU s 1 * NhU s 1 0 * NhU s 1 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, whU, NhU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem hU_11 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).h11 =
      whU s 0 * NhU s 0 1 * NhU s 0 1 + whU s 1 * NhU s 1 1 * NhU s 1 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, whU, NhU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

/-- The weights of the factorization of the block `t` of `certU`. -/
noncomputable def wtU (s : ℝ) : Fin 4 → ℝ :=
    ![1 / (4 * (s + 3) ^ 3 * (s + 4) ^ 4 * (5 * s ^ 2 + 16 * s + 9)), 1 / (4 * (s + 2) ^ 2 *
      (s + 3) ^ 3 * (s + 4) ^ 4 * (3 * s ^ 2 + 8 * s + 7)), 1 / (4 * (s + 1) * (s + 2) * (s +
      3) ^ 3 * (s + 4) ^ 4 * (3 * s ^ 2 + 8 * s + 7) * (5 * s ^ 2 + 16 * s + 9) * (13 * s ^ 4
      + 80 * s ^ 3 + 170 * s ^ 2 + 160 * s + 45)), (41 * s ^ 13 + 1416 * s ^ 12 + 22795 * s ^
      11 + 226314 * s ^ 10 + 1532539 * s ^ 9 + 7377996 * s ^ 8 + 25618557 * s ^ 7 + 64095618 *
      s ^ 6 + 114017000 * s ^ 5 + 140196016 * s ^ 4 + 113049428 * s ^ 3 + 53977592 * s ^ 2 +
      12214832 * s + 743456) / (4 * (s + 1) * (s + 2) ^ 2 * (s + 3) ^ 3 * (s + 4) ^ 4 * (13 *
      s ^ 4 + 80 * s ^ 3 + 170 * s ^ 2 + 160 * s + 45))]

/-- The factors of the block `t` of `certU`. -/
def NtU (s : ℝ) : Fin 4 → Fin 5 → ℝ :=
    ![![s ^ 5 + 12 * s ^ 4 + 56 * s ^ 3 + 132 * s ^ 2 + 171 * s + 108, -5 * s ^ 5 - 71 * s ^ 4
      - 385 * s ^ 3 - 979 * s ^ 2 - 1128 * s - 432, 10 * s ^ 5 + 142 * s ^ 4 + 770 * s ^ 3 +
      1958 * s ^ 2 + 2256 * s + 864, 5 * s ^ 5 + 57 * s ^ 4 + 222 * s ^ 3 + 248 * s ^ 2 - 360
      * s - 712, 4 * s ^ 5 + 51 * s ^ 4 + 251 * s ^ 3 + 604 * s ^ 2 + 770 * s + 500], ![-s ^ 6
      - 14 * s ^ 5 - 80 * s ^ 4 - 244 * s ^ 3 - 435 * s ^ 2 - 450 * s - 216, 3 * s ^ 6 + 47 *
      s ^ 5 + 297 * s ^ 4 + 971 * s ^ 3 + 1746 * s ^ 2 + 1664 * s + 672, 0, 5 * s ^ 6 + 71 * s
      ^ 5 + 406 * s ^ 4 + 1174 * s ^ 3 + 1764 * s ^ 2 + 1256 * s + 304, -2 * s ^ 6 - 41 * s ^
      5 - 323 * s ^ 4 - 1264 * s ^ 3 - 2574 * s ^ 2 - 2536 * s - 920], ![26 * s ^ 9 + 498 * s
      ^ 8 + 4110 * s ^ 7 + 19170 * s ^ 6 + 55674 * s ^ 5 + 104382 * s ^ 4 + 126130 * s ^ 3 +
      94110 * s ^ 2 + 38700 * s + 6480, 0, 0, -55 * s ^ 9 - 1155 * s ^ 8 - 10474 * s ^ 7 -
      53832 * s ^ 6 - 172831 * s ^ 5 - 359455 * s ^ 4 - 483876 * s ^ 3 - 405042 * s ^ 2 -
      188888 * s - 35832, -26 * s ^ 9 - 521 * s ^ 8 - 4429 * s ^ 7 - 20808 * s ^ 6 - 58926 * s
      ^ 5 - 102689 * s ^ 4 - 107021 * s ^ 3 - 59782 * s ^ 2 - 11954 * s + 636], ![0, 0, 0, s +
      2, -1]]

theorem wtU_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 4) : 0 ≤ wtU s r := by
  fin_cases r <;>
    simp only [wtU, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem tU_00 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t00 =
      wtU s 0 * NtU s 0 0 * NtU s 0 0 + wtU s 1 * NtU s 1 0 * NtU s 1 0 + wtU s 2 * NtU s 2 0
        * NtU s 2 0 + wtU s 3 * NtU s 3 0 * NtU s 3 0 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tU_01 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t01 =
      wtU s 0 * NtU s 0 0 * NtU s 0 1 + wtU s 1 * NtU s 1 0 * NtU s 1 1 + wtU s 2 * NtU s 2 0
        * NtU s 2 1 + wtU s 3 * NtU s 3 0 * NtU s 3 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tU_02 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t02 =
      wtU s 0 * NtU s 0 0 * NtU s 0 2 + wtU s 1 * NtU s 1 0 * NtU s 1 2 + wtU s 2 * NtU s 2 0
        * NtU s 2 2 + wtU s 3 * NtU s 3 0 * NtU s 3 2 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tU_03 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t03 =
      wtU s 0 * NtU s 0 0 * NtU s 0 3 + wtU s 1 * NtU s 1 0 * NtU s 1 3 + wtU s 2 * NtU s 2 0
        * NtU s 2 3 + wtU s 3 * NtU s 3 0 * NtU s 3 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tU_04 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t04 =
      wtU s 0 * NtU s 0 0 * NtU s 0 4 + wtU s 1 * NtU s 1 0 * NtU s 1 4 + wtU s 2 * NtU s 2 0
        * NtU s 2 4 + wtU s 3 * NtU s 3 0 * NtU s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tU_11 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t11 =
      wtU s 0 * NtU s 0 1 * NtU s 0 1 + wtU s 1 * NtU s 1 1 * NtU s 1 1 + wtU s 2 * NtU s 2 1
        * NtU s 2 1 + wtU s 3 * NtU s 3 1 * NtU s 3 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tU_12 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t12 =
      wtU s 0 * NtU s 0 1 * NtU s 0 2 + wtU s 1 * NtU s 1 1 * NtU s 1 2 + wtU s 2 * NtU s 2 1
        * NtU s 2 2 + wtU s 3 * NtU s 3 1 * NtU s 3 2 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tU_13 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t13 =
      wtU s 0 * NtU s 0 1 * NtU s 0 3 + wtU s 1 * NtU s 1 1 * NtU s 1 3 + wtU s 2 * NtU s 2 1
        * NtU s 2 3 + wtU s 3 * NtU s 3 1 * NtU s 3 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tU_14 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t14 =
      wtU s 0 * NtU s 0 1 * NtU s 0 4 + wtU s 1 * NtU s 1 1 * NtU s 1 4 + wtU s 2 * NtU s 2 1
        * NtU s 2 4 + wtU s 3 * NtU s 3 1 * NtU s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tU_22 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t22 =
      wtU s 0 * NtU s 0 2 * NtU s 0 2 + wtU s 1 * NtU s 1 2 * NtU s 1 2 + wtU s 2 * NtU s 2 2
        * NtU s 2 2 + wtU s 3 * NtU s 3 2 * NtU s 3 2 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tU_23 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t23 =
      wtU s 0 * NtU s 0 2 * NtU s 0 3 + wtU s 1 * NtU s 1 2 * NtU s 1 3 + wtU s 2 * NtU s 2 2
        * NtU s 2 3 + wtU s 3 * NtU s 3 2 * NtU s 3 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tU_24 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t24 =
      wtU s 0 * NtU s 0 2 * NtU s 0 4 + wtU s 1 * NtU s 1 2 * NtU s 1 4 + wtU s 2 * NtU s 2 2
        * NtU s 2 4 + wtU s 3 * NtU s 3 2 * NtU s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tU_33 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t33 =
      wtU s 0 * NtU s 0 3 * NtU s 0 3 + wtU s 1 * NtU s 1 3 * NtU s 1 3 + wtU s 2 * NtU s 2 3
        * NtU s 2 3 + wtU s 3 * NtU s 3 3 * NtU s 3 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tU_34 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t34 =
      wtU s 0 * NtU s 0 3 * NtU s 0 4 + wtU s 1 * NtU s 1 3 * NtU s 1 4 + wtU s 2 * NtU s 2 3
        * NtU s 2 4 + wtU s 3 * NtU s 3 3 * NtU s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tU_44 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).t44 =
      wtU s 0 * NtU s 0 4 * NtU s 0 4 + wtU s 1 * NtU s 1 4 * NtU s 1 4 + wtU s 2 * NtU s 2 4
        * NtU s 2 4 + wtU s 3 * NtU s 3 4 * NtU s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wtU, NtU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

/-- The weights of the factorization of the block `s` of `certU`. -/
noncomputable def wsU (s : ℝ) : Fin 4 → ℝ :=
    ![1 / (4 * (s + 3) * (s + 4) ^ 4 * (7 * s ^ 3 + 39 * s ^ 2 + 58 * s + 20)), 1 / (16 * (s +
      2) * (s + 4) ^ 5 * (3 * s + 1) * (7 * s ^ 3 + 39 * s ^ 2 + 58 * s + 20)), 1 / (16 * (s +
      2) * (s + 4) ^ 5 * (3 * s + 1) * (53 * s ^ 5 + 469 * s ^ 4 + 1854 * s ^ 3 + 3644 * s ^ 2
      + 3136 * s + 656)), (s + 2) * (209 * s ^ 12 + 8124 * s ^ 11 + 134449 * s ^ 10 + 1291406
      * s ^ 9 + 8130328 * s ^ 8 + 35534144 * s ^ 7 + 110496532 * s ^ 6 + 244921672 * s ^ 5 +
      379525776 * s ^ 4 + 392229984 * s ^ 3 + 245486464 * s ^ 2 + 74390016 * s + 4228096) / (4
      * (s + 3) * (s + 4) ^ 5 * (53 * s ^ 5 + 469 * s ^ 4 + 1854 * s ^ 3 + 3644 * s ^ 2 + 3136
      * s + 656))]

/-- The factors of the block `s` of `certU`. -/
def NsU (s : ℝ) : Fin 4 → Fin 5 → ℝ :=
    ![![-7 * s ^ 5 - 91 * s ^ 4 - 440 * s ^ 3 - 962 * s ^ 2 - 912 * s - 288, 9 * s ^ 5 + 121 *
      s ^ 4 + 596 * s ^ 3 + 1318 * s ^ 2 + 1272 * s + 424, 14 * s ^ 5 + 190 * s ^ 4 + 964 * s
      ^ 3 + 2216 * s ^ 2 + 2176 * s + 640, 6 * s ^ 5 + 78 * s ^ 4 + 364 * s ^ 3 + 696 * s ^ 2
      + 384 * s - 128, s ^ 5 + 9 * s ^ 4 - 4 * s ^ 3 - 202 * s ^ 2 - 520 * s - 344], ![7 * s ^
      6 + 139 * s ^ 5 + 1046 * s ^ 4 + 3788 * s ^ 3 + 6808 * s ^ 2 + 5504 * s + 1408, -20 * s
      ^ 6 - 296 * s ^ 5 - 1748 * s ^ 4 - 5064 * s ^ 3 - 7208 * s ^ 2 - 4480 * s - 864, 0, 24 *
      s ^ 6 + 392 * s ^ 5 + 2528 * s ^ 4 + 8096 * s ^ 3 + 13184 * s ^ 2 + 9728 * s + 2048, 4 *
      s ^ 6 + 96 * s ^ 5 + 780 * s ^ 4 + 3032 * s ^ 3 + 5976 * s ^ 2 + 5248 * s + 1184], ![53
      * s ^ 7 + 893 * s ^ 6 + 6454 * s ^ 5 + 25980 * s ^ 4 + 61952 * s ^ 3 + 84048 * s ^ 2 +
      55424 * s + 10496, -112 * s ^ 7 - 1796 * s ^ 6 - 12700 * s ^ 5 - 51080 * s ^ 4 - 123144
      * s ^ 3 - 170000 * s ^ 2 - 114848 * s - 23360, 0, 0, -112 * s ^ 7 - 1796 * s ^ 6 - 12700
      * s ^ 5 - 51080 * s ^ 4 - 123144 * s ^ 3 - 170000 * s ^ 2 - 114848 * s - 23360], ![0, 1,
      0, 0, 1]]

theorem wsU_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 4) : 0 ≤ wsU s r := by
  fin_cases r <;>
    simp only [wsU, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem sU_00 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s00 =
      wsU s 0 * NsU s 0 0 * NsU s 0 0 + wsU s 1 * NsU s 1 0 * NsU s 1 0 + wsU s 2 * NsU s 2 0
        * NsU s 2 0 + wsU s 3 * NsU s 3 0 * NsU s 3 0 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sU_01 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s01 =
      wsU s 0 * NsU s 0 0 * NsU s 0 1 + wsU s 1 * NsU s 1 0 * NsU s 1 1 + wsU s 2 * NsU s 2 0
        * NsU s 2 1 + wsU s 3 * NsU s 3 0 * NsU s 3 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sU_02 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s02 =
      wsU s 0 * NsU s 0 0 * NsU s 0 2 + wsU s 1 * NsU s 1 0 * NsU s 1 2 + wsU s 2 * NsU s 2 0
        * NsU s 2 2 + wsU s 3 * NsU s 3 0 * NsU s 3 2 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sU_03 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s03 =
      wsU s 0 * NsU s 0 0 * NsU s 0 3 + wsU s 1 * NsU s 1 0 * NsU s 1 3 + wsU s 2 * NsU s 2 0
        * NsU s 2 3 + wsU s 3 * NsU s 3 0 * NsU s 3 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sU_04 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s04 =
      wsU s 0 * NsU s 0 0 * NsU s 0 4 + wsU s 1 * NsU s 1 0 * NsU s 1 4 + wsU s 2 * NsU s 2 0
        * NsU s 2 4 + wsU s 3 * NsU s 3 0 * NsU s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sU_11 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s11 =
      wsU s 0 * NsU s 0 1 * NsU s 0 1 + wsU s 1 * NsU s 1 1 * NsU s 1 1 + wsU s 2 * NsU s 2 1
        * NsU s 2 1 + wsU s 3 * NsU s 3 1 * NsU s 3 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sU_12 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s12 =
      wsU s 0 * NsU s 0 1 * NsU s 0 2 + wsU s 1 * NsU s 1 1 * NsU s 1 2 + wsU s 2 * NsU s 2 1
        * NsU s 2 2 + wsU s 3 * NsU s 3 1 * NsU s 3 2 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sU_13 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s13 =
      wsU s 0 * NsU s 0 1 * NsU s 0 3 + wsU s 1 * NsU s 1 1 * NsU s 1 3 + wsU s 2 * NsU s 2 1
        * NsU s 2 3 + wsU s 3 * NsU s 3 1 * NsU s 3 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sU_14 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s14 =
      wsU s 0 * NsU s 0 1 * NsU s 0 4 + wsU s 1 * NsU s 1 1 * NsU s 1 4 + wsU s 2 * NsU s 2 1
        * NsU s 2 4 + wsU s 3 * NsU s 3 1 * NsU s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sU_22 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s22 =
      wsU s 0 * NsU s 0 2 * NsU s 0 2 + wsU s 1 * NsU s 1 2 * NsU s 1 2 + wsU s 2 * NsU s 2 2
        * NsU s 2 2 + wsU s 3 * NsU s 3 2 * NsU s 3 2 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sU_23 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s23 =
      wsU s 0 * NsU s 0 2 * NsU s 0 3 + wsU s 1 * NsU s 1 2 * NsU s 1 3 + wsU s 2 * NsU s 2 2
        * NsU s 2 3 + wsU s 3 * NsU s 3 2 * NsU s 3 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sU_24 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s24 =
      wsU s 0 * NsU s 0 2 * NsU s 0 4 + wsU s 1 * NsU s 1 2 * NsU s 1 4 + wsU s 2 * NsU s 2 2
        * NsU s 2 4 + wsU s 3 * NsU s 3 2 * NsU s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sU_33 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s33 =
      wsU s 0 * NsU s 0 3 * NsU s 0 3 + wsU s 1 * NsU s 1 3 * NsU s 1 3 + wsU s 2 * NsU s 2 3
        * NsU s 2 3 + wsU s 3 * NsU s 3 3 * NsU s 3 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sU_34 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s34 =
      wsU s 0 * NsU s 0 3 * NsU s 0 4 + wsU s 1 * NsU s 1 3 * NsU s 1 4 + wsU s 2 * NsU s 2 3
        * NsU s 2 4 + wsU s 3 * NsU s 3 3 * NsU s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sU_44 {s : ℝ} (hs : 0 ≤ s) :
    (certU (s + 4)).s44 =
      wsU s 0 * NsU s 0 4 * NsU s 0 4 + wsU s 1 * NsU s 1 4 * NsU s 1 4 + wsU s 2 * NsU s 2 4
        * NsU s 2 4 + wsU s 3 * NsU s 3 4 * NsU s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certU, wsU, NsU, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem certU_nonneg {s : ℝ} (hs : 0 ≤ s) : (certU (s + 4)).Nonneg where
  G := by
    refine ⟨2, wgU s, NgU s, wgU_nonneg hs, fun i j => ?_⟩
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact gU_00 hs
    · exact gU_01 hs
    · exact (gU_01 hs).trans (by ring)
    · exact gU_11 hs
  H := by
    refine ⟨2, whU s, NhU s, whU_nonneg hs, fun i j => ?_⟩
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact hU_00 hs
    · exact hU_01 hs
    · exact (hU_01 hs).trans (by ring)
    · exact hU_11 hs
  T := by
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
  S := by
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
  r0 := by
    have h : 0 ≤ s + 4 - 3 := by linarith
    simp only [certU]
    positivity
  r1 := by
    have h : 0 ≤ s + 4 - 3 := by linarith
    simp only [certU]
    positivity

/-- The weights of the factorization of the block `g` of `certL`. -/
noncomputable def wgL (s : ℝ) : Fin 2 → ℝ :=
    ![1 / (32 * (s + 4) ^ 3 * (8 * s + 5)), (175 * s ^ 4 + 400 * s ^ 3 - 1534 * s ^ 2 + 2288 *
      s + 911) / (32 * (s + 4) ^ 3 * (8 * s + 5))]

/-- The factors of the block `g` of `certL`. -/
def NgL (s : ℝ) : Fin 2 → Fin 2 → ℝ :=
    ![![9 * s ^ 2 + 72 * s + 7, 16 * s ^ 2 + 74 * s + 40], ![1, 0]]

theorem wgL_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 2) : 0 ≤ wgL s r := by
  have h : 0 ≤ 400 * s ^ 2 - 1534 * s + 2288 := by nlinarith [sq_nonneg (800 * s - 1534)]
  have h' : 0 ≤ 175 * s ^ 4 + 400 * s ^ 3 - 1534 * s ^ 2 + 2288 * s + 911 := by
    have : 0 ≤ 175 * s ^ 4 + s * (400 * s ^ 2 - 1534 * s + 2288) + 911 := by positivity
    linarith
  fin_cases r <;>
    simp only [wgL, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem gL_00 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).g00 =
      wgL s 0 * NgL s 0 0 * NgL s 0 0 + wgL s 1 * NgL s 1 0 * NgL s 1 0 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wgL, NgL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem gL_01 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).g01 =
      wgL s 0 * NgL s 0 0 * NgL s 0 1 + wgL s 1 * NgL s 1 0 * NgL s 1 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wgL, NgL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem gL_11 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).g11 =
      wgL s 0 * NgL s 0 1 * NgL s 0 1 + wgL s 1 * NgL s 1 1 * NgL s 1 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wgL, NgL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

/-- The weights of the factorization of the block `h` of `certL`. -/
noncomputable def whL (s : ℝ) : Fin 2 → ℝ :=
    ![1 / (8 * (s + 4) ^ 2 * (11 * s + 12)), (228 * s ^ 4 + 2263 * s ^ 3 + 6479 * s ^ 2 + 9537
      * s + 1908) / (2 * (s + 4) ^ 2 * (11 * s + 12))]

/-- The factors of the block `h` of `certL`. -/
def NhL (s : ℝ) : Fin 2 → Fin 2 → ℝ :=
    ![![11 * s ^ 2 + 56 * s + 48, -s ^ 2 - 64 * s + 48], ![0, 1]]

theorem whL_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 2) : 0 ≤ whL s r := by
  fin_cases r <;>
    simp only [whL, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem hL_00 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).h00 =
      whL s 0 * NhL s 0 0 * NhL s 0 0 + whL s 1 * NhL s 1 0 * NhL s 1 0 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, whL, NhL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem hL_01 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).h01 =
      whL s 0 * NhL s 0 0 * NhL s 0 1 + whL s 1 * NhL s 1 0 * NhL s 1 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, whL, NhL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem hL_11 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).h11 =
      whL s 0 * NhL s 0 1 * NhL s 0 1 + whL s 1 * NhL s 1 1 * NhL s 1 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, whL, NhL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

/-- The weights of the factorization of the block `t` of `certL`. -/
noncomputable def wtL (s : ℝ) : Fin 5 → ℝ :=
    ![1 / (32 * (s + 1) ^ 2 * (s + 2) ^ 2 * (s + 3) ^ 4 * (s + 4) ^ 2 * (8 * s ^ 3 + 69 * s ^
      2 + 260 * s + 236)), 1 / (32 * (s + 1) ^ 2 * (s + 2) ^ 2 * (s + 3) ^ 4 * (s + 4) ^ 4 *
      (8 * s ^ 3 + 69 * s ^ 2 + 260 * s + 236) * (88 * s ^ 6 + 1383 * s ^ 5 + 9510 * s ^ 4 +
      35699 * s ^ 3 + 68336 * s ^ 2 + 69972 * s + 16272)), 1 / (128 * (s + 1) ^ 2 * (s + 2) ^
      2 * (s + 3) ^ 2 * (s + 4) ^ 4 * (8 * s + 5) * (228 * s ^ 4 + 2263 * s ^ 3 + 6479 * s ^ 2
      + 9537 * s + 1908) * (88 * s ^ 6 + 1383 * s ^ 5 + 9510 * s ^ 4 + 35699 * s ^ 3 + 68336 *
      s ^ 2 + 69972 * s + 16272)), 1 / (128 * (s + 1) ^ 2 * (s + 2) ^ 2 * (s + 3) ^ 2 * (s +
      4) ^ 4 * (8 * s + 5) * (228 * s ^ 4 + 2263 * s ^ 3 + 6479 * s ^ 2 + 9537 * s + 1908) *
      (15656 * s ^ 10 + 639481 * s ^ 9 + 7701944 * s ^ 8 + 45994970 * s ^ 7 + 173584296 * s ^
      6 + 459630461 * s ^ 5 + 862381332 * s ^ 4 + 995270220 * s ^ 3 + 545543536 * s ^ 2 +
      100268580 * s + 1084788)), (10784 * s ^ 21 + 2741684 * s ^ 20 + 120344652 * s ^ 19 +
      2528785928 * s ^ 18 + 32433094728 * s ^ 17 + 283546084268 * s ^ 16 + 1805485986319 * s ^
      15 + 8780006609960 * s ^ 14 + 33846750195278 * s ^ 13 + 106437142510344 * s ^ 12 +
      277735984967407 * s ^ 11 + 602194793477212 * s ^ 10 + 1068420177219028 * s ^ 9 +
      1506878838778544 * s ^ 8 + 1625638127501324 * s ^ 7 + 1280610681724412 * s ^ 6 +
      697577674043840 * s ^ 5 + 247507979698432 * s ^ 4 + 54180361775424 * s ^ 3 +
      6649715480640 * s ^ 2 + 219902584320 * s + 1718461440) / (32 * (s + 1) ^ 2 * (s + 2) ^ 2
      * (s + 3) ^ 2 * (s + 4) ^ 4 * (15656 * s ^ 10 + 639481 * s ^ 9 + 7701944 * s ^ 8 +
      45994970 * s ^ 7 + 173584296 * s ^ 6 + 459630461 * s ^ 5 + 862381332 * s ^ 4 + 995270220
      * s ^ 3 + 545543536 * s ^ 2 + 100268580 * s + 1084788))]

/-- The factors of the block `t` of `certL`. -/
def NtL (s : ℝ) : Fin 5 → Fin 5 → ℝ :=
    ![![4 * s ^ 6 + 68 * s ^ 5 + 468 * s ^ 4 + 1660 * s ^ 3 + 3176 * s ^ 2 + 3072 * s + 1152,
      12 * s ^ 6 + 186 * s ^ 5 + 953 * s ^ 4 + 2221 * s ^ 3 + 3678 * s ^ 2 + 5092 * s + 2280,
      16 * s ^ 7 + 262 * s ^ 6 + 2022 * s ^ 5 + 8922 * s ^ 4 + 22278 * s ^ 3 + 28772 * s ^ 2 +
      15992 * s + 2352, 16 * s ^ 7 + 118 * s ^ 6 - 274 * s ^ 5 - 5382 * s ^ 4 - 21082 * s ^ 3
      - 36244 * s ^ 2 - 27992 * s - 7824, 16 * s ^ 7 + 282 * s ^ 6 + 2226 * s ^ 5 + 9778 * s ^
      4 + 24998 * s ^ 3 + 36452 * s ^ 2 + 27768 * s + 8496], ![72 * s ^ 11 + 2245 * s ^ 10 +
      31099 * s ^ 9 + 252739 * s ^ 8 + 1328331 * s ^ 7 + 4682729 * s ^ 6 + 11126901 * s ^ 5 +
      17477297 * s ^ 4 + 17290793 * s ^ 3 + 9763062 * s ^ 2 + 2499156 * s + 98280, -152 * s ^
      11 - 4447 * s ^ 10 - 61116 * s ^ 9 - 510104 * s ^ 8 - 2834336 * s ^ 7 - 10851879 * s ^ 6
      - 28759638 * s ^ 5 - 52042004 * s ^ 4 - 62368680 * s ^ 3 - 46325120 * s ^ 2 - 18131904 *
      s - 2590848, 176 * s ^ 11 + 5406 * s ^ 10 + 75646 * s ^ 9 + 635406 * s ^ 8 + 3535762 * s
      ^ 7 + 13562028 * s ^ 6 + 36281640 * s ^ 5 + 67228432 * s ^ 4 + 83766272 * s ^ 3 +
      65348096 * s ^ 2 + 27285504 * s + 4165632, -16 * s ^ 11 - 1434 * s ^ 10 - 31850 * s ^ 9
      - 345898 * s ^ 8 - 2207782 * s ^ 7 - 8906708 * s ^ 6 - 23331464 * s ^ 5 - 39648400 * s ^
      4 - 42365952 * s ^ 3 - 25860608 * s ^ 2 - 6567936 * s + 258048, 0], ![-3800 * s ^ 11 -
      92607 * s ^ 10 - 1021867 * s ^ 9 - 6772602 * s ^ 8 - 29884562 * s ^ 7 - 92042639 * s ^ 6
      - 200744387 * s ^ 5 - 305050096 * s ^ 4 - 308489288 * s ^ 3 - 191635464 * s ^ 2 -
      63301536 * s - 7852032, 24 * s ^ 11 - 8849 * s ^ 10 - 167276 * s ^ 9 - 1358151 * s ^ 8 -
      5988640 * s ^ 7 - 14351388 * s ^ 6 - 14272832 * s ^ 5 + 10648960 * s ^ 4 + 44020160 * s
      ^ 3 + 47670784 * s ^ 2 + 22001664 * s + 3354624, 0, 14592 * s ^ 11 + 416608 * s ^ 10 +
      5187864 * s ^ 9 + 37280488 * s ^ 8 + 172128160 * s ^ 7 + 536549416 * s ^ 6 + 1148829928
      * s ^ 5 + 1672625712 * s ^ 4 + 1589490688 * s ^ 3 + 908560896 * s ^ 2 + 269088768 * s +
      29306880, 0], ![15656 * s ^ 13 + 733417 * s ^ 12 + 11711046 * s ^ 11 + 99334861 * s ^ 10
      + 538112386 * s ^ 9 + 2053292571 * s ^ 8 + 5805561174 * s ^ 7 + 12266999059 * s ^ 6 +
      18761142274 * s ^ 5 + 19495790208 * s ^ 4 + 12575296484 * s ^ 3 + 4382724324 * s ^ 2 +
      613544148 * s + 6508728, -16872 * s ^ 13 - 1249849 * s ^ 12 - 24369533 * s ^ 11 -
      239233573 * s ^ 10 - 1443599363 * s ^ 9 - 5891704494 * s ^ 8 - 17077076312 * s ^ 7 -
      35601141912 * s ^ 6 - 52267534296 * s ^ 5 - 51447149532 * s ^ 4 - 31405831752 * s ^ 3 -
      10245953440 * s ^ 2 - 1302253248 * s - 14334336, 0, 0, 0], ![0, 1, 0, 0, 0]]

theorem wtL_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 5) : 0 ≤ wtL s r := by
  fin_cases r <;>
    simp only [wtL, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem tL_00 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t00 =
      wtL s 0 * NtL s 0 0 * NtL s 0 0 + wtL s 1 * NtL s 1 0 * NtL s 1 0 + wtL s 2 * NtL s 2 0
        * NtL s 2 0 + wtL s 3 * NtL s 3 0 * NtL s 3 0 + wtL s 4 * NtL s 4 0 * NtL s 4 0 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tL_01 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t01 =
      wtL s 0 * NtL s 0 0 * NtL s 0 1 + wtL s 1 * NtL s 1 0 * NtL s 1 1 + wtL s 2 * NtL s 2 0
        * NtL s 2 1 + wtL s 3 * NtL s 3 0 * NtL s 3 1 + wtL s 4 * NtL s 4 0 * NtL s 4 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tL_02 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t02 =
      wtL s 0 * NtL s 0 0 * NtL s 0 2 + wtL s 1 * NtL s 1 0 * NtL s 1 2 + wtL s 2 * NtL s 2 0
        * NtL s 2 2 + wtL s 3 * NtL s 3 0 * NtL s 3 2 + wtL s 4 * NtL s 4 0 * NtL s 4 2 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tL_03 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t03 =
      wtL s 0 * NtL s 0 0 * NtL s 0 3 + wtL s 1 * NtL s 1 0 * NtL s 1 3 + wtL s 2 * NtL s 2 0
        * NtL s 2 3 + wtL s 3 * NtL s 3 0 * NtL s 3 3 + wtL s 4 * NtL s 4 0 * NtL s 4 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tL_04 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t04 =
      wtL s 0 * NtL s 0 0 * NtL s 0 4 + wtL s 1 * NtL s 1 0 * NtL s 1 4 + wtL s 2 * NtL s 2 0
        * NtL s 2 4 + wtL s 3 * NtL s 3 0 * NtL s 3 4 + wtL s 4 * NtL s 4 0 * NtL s 4 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tL_11 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t11 =
      wtL s 0 * NtL s 0 1 * NtL s 0 1 + wtL s 1 * NtL s 1 1 * NtL s 1 1 + wtL s 2 * NtL s 2 1
        * NtL s 2 1 + wtL s 3 * NtL s 3 1 * NtL s 3 1 + wtL s 4 * NtL s 4 1 * NtL s 4 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tL_12 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t12 =
      wtL s 0 * NtL s 0 1 * NtL s 0 2 + wtL s 1 * NtL s 1 1 * NtL s 1 2 + wtL s 2 * NtL s 2 1
        * NtL s 2 2 + wtL s 3 * NtL s 3 1 * NtL s 3 2 + wtL s 4 * NtL s 4 1 * NtL s 4 2 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tL_13 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t13 =
      wtL s 0 * NtL s 0 1 * NtL s 0 3 + wtL s 1 * NtL s 1 1 * NtL s 1 3 + wtL s 2 * NtL s 2 1
        * NtL s 2 3 + wtL s 3 * NtL s 3 1 * NtL s 3 3 + wtL s 4 * NtL s 4 1 * NtL s 4 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tL_14 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t14 =
      wtL s 0 * NtL s 0 1 * NtL s 0 4 + wtL s 1 * NtL s 1 1 * NtL s 1 4 + wtL s 2 * NtL s 2 1
        * NtL s 2 4 + wtL s 3 * NtL s 3 1 * NtL s 3 4 + wtL s 4 * NtL s 4 1 * NtL s 4 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tL_22 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t22 =
      wtL s 0 * NtL s 0 2 * NtL s 0 2 + wtL s 1 * NtL s 1 2 * NtL s 1 2 + wtL s 2 * NtL s 2 2
        * NtL s 2 2 + wtL s 3 * NtL s 3 2 * NtL s 3 2 + wtL s 4 * NtL s 4 2 * NtL s 4 2 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tL_23 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t23 =
      wtL s 0 * NtL s 0 2 * NtL s 0 3 + wtL s 1 * NtL s 1 2 * NtL s 1 3 + wtL s 2 * NtL s 2 2
        * NtL s 2 3 + wtL s 3 * NtL s 3 2 * NtL s 3 3 + wtL s 4 * NtL s 4 2 * NtL s 4 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tL_24 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t24 =
      wtL s 0 * NtL s 0 2 * NtL s 0 4 + wtL s 1 * NtL s 1 2 * NtL s 1 4 + wtL s 2 * NtL s 2 2
        * NtL s 2 4 + wtL s 3 * NtL s 3 2 * NtL s 3 4 + wtL s 4 * NtL s 4 2 * NtL s 4 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tL_33 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t33 =
      wtL s 0 * NtL s 0 3 * NtL s 0 3 + wtL s 1 * NtL s 1 3 * NtL s 1 3 + wtL s 2 * NtL s 2 3
        * NtL s 2 3 + wtL s 3 * NtL s 3 3 * NtL s 3 3 + wtL s 4 * NtL s 4 3 * NtL s 4 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tL_34 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t34 =
      wtL s 0 * NtL s 0 3 * NtL s 0 4 + wtL s 1 * NtL s 1 3 * NtL s 1 4 + wtL s 2 * NtL s 2 3
        * NtL s 2 4 + wtL s 3 * NtL s 3 3 * NtL s 3 4 + wtL s 4 * NtL s 4 3 * NtL s 4 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem tL_44 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).t44 =
      wtL s 0 * NtL s 0 4 * NtL s 0 4 + wtL s 1 * NtL s 1 4 * NtL s 1 4 + wtL s 2 * NtL s 2 4
        * NtL s 2 4 + wtL s 3 * NtL s 3 4 * NtL s 3 4 + wtL s 4 * NtL s 4 4 * NtL s 4 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wtL, NtL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

/-- The weights of the factorization of the block `s` of `certL`. -/
noncomputable def wsL (s : ℝ) : Fin 4 → ℝ :=
    ![1 / (8 * (s + 1) ^ 2 * (s + 3) * (s + 4) ^ 2 * (75 * s ^ 3 + 334 * s ^ 2 + 384 * s +
      192)), 1 / (16 * (s + 1) ^ 2 * (s + 2) * (s + 4) ^ 3 * (11 * s + 12) * (2 * s ^ 2 + 2 *
      s + 1) * (75 * s ^ 3 + 334 * s ^ 2 + 384 * s + 192)), 1 / (128 * (s + 1) ^ 2 * (s + 2) *
      (s + 3) * (s + 4) ^ 3 * (11 * s + 12) * (228 * s ^ 4 + 2263 * s ^ 3 + 6479 * s ^ 2 +
      9537 * s + 1908)), (1146 * s ^ 15 + 455062 * s ^ 14 + 7881763 * s ^ 13 + 60464668 * s ^
      12 + 271446089 * s ^ 11 + 799275024 * s ^ 10 + 1593384044 * s ^ 9 + 2083618024 * s ^ 8 +
      1735598744 * s ^ 7 + 1115942816 * s ^ 6 + 879618976 * s ^ 5 + 749560256 * s ^ 4 +
      447267968 * s ^ 3 + 189417984 * s ^ 2 + 52180992 * s + 4091904) / (128 * (s + 1) ^ 2 *
      (s + 2) * (s + 3) * (s + 4) ^ 3 * (2 * s ^ 2 + 2 * s + 1) * (228 * s ^ 4 + 2263 * s ^ 3
      + 6479 * s ^ 2 + 9537 * s + 1908))]

/-- The factors of the block `s` of `certL`. -/
def NsL (s : ℝ) : Fin 4 → Fin 5 → ℝ :=
    ![![-36 * s ^ 5 - 232 * s ^ 4 - 532 * s ^ 3 - 616 * s ^ 2 - 520 * s - 336, 63 * s ^ 5 +
      505 * s ^ 4 + 1346 * s ^ 3 + 1672 * s ^ 2 + 1536 * s + 768, 75 * s ^ 5 + 709 * s ^ 4 +
      2354 * s ^ 3 + 3448 * s ^ 2 + 2496 * s + 768, 11 * s ^ 5 + 69 * s ^ 4 + 82 * s ^ 3 - 40
      * s ^ 2 + 128 * s, -s ^ 5 - 135 * s ^ 4 - 926 * s ^ 3 - 1816 * s ^ 2 - 832 * s], ![-51 *
      s ^ 7 + 900 * s ^ 6 + 6093 * s ^ 5 + 10974 * s ^ 4 + 5384 * s ^ 3 - 5760 * s ^ 2 - 7232
      * s - 2688, -192 * s ^ 7 - 3456 * s ^ 6 - 19488 * s ^ 5 - 46176 * s ^ 4 - 51840 * s ^ 3
      - 29568 * s ^ 2 - 7680 * s, 0, 176 * s ^ 7 + 2480 * s ^ 6 + 13848 * s ^ 5 + 39488 * s ^
      4 + 62304 * s ^ 3 + 55424 * s ^ 2 + 27136 * s + 6144, -16 * s ^ 7 - 976 * s ^ 6 - 5640 *
      s ^ 5 - 6688 * s ^ 4 + 10464 * s ^ 3 + 25856 * s ^ 2 + 19456 * s + 6144], ![-1017 * s ^
      7 - 18179 * s ^ 6 - 117238 * s ^ 5 - 410888 * s ^ 4 - 841284 * s ^ 3 - 919272 * s ^ 2 -
      475776 * s - 65664, 1824 * s ^ 7 + 30872 * s ^ 6 + 204096 * s ^ 5 + 707168 * s ^ 4 +
      1419816 * s ^ 3 + 1589648 * s ^ 2 + 824064 * s + 122112, 0, 0, 1824 * s ^ 7 + 30872 * s
      ^ 6 + 204096 * s ^ 5 + 707168 * s ^ 4 + 1419816 * s ^ 3 + 1589648 * s ^ 2 + 824064 * s +
      122112], ![1, 0, 0, 0, 0]]

theorem wsL_nonneg {s : ℝ} (hs : 0 ≤ s) (r : Fin 4) : 0 ≤ wsL s r := by
  fin_cases r <;>
    simp only [wsL, Fin.reduceFinMk, Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>
    positivity

theorem sL_00 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s00 =
      wsL s 0 * NsL s 0 0 * NsL s 0 0 + wsL s 1 * NsL s 1 0 * NsL s 1 0 + wsL s 2 * NsL s 2 0
        * NsL s 2 0 + wsL s 3 * NsL s 3 0 * NsL s 3 0 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sL_01 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s01 =
      wsL s 0 * NsL s 0 0 * NsL s 0 1 + wsL s 1 * NsL s 1 0 * NsL s 1 1 + wsL s 2 * NsL s 2 0
        * NsL s 2 1 + wsL s 3 * NsL s 3 0 * NsL s 3 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sL_02 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s02 =
      wsL s 0 * NsL s 0 0 * NsL s 0 2 + wsL s 1 * NsL s 1 0 * NsL s 1 2 + wsL s 2 * NsL s 2 0
        * NsL s 2 2 + wsL s 3 * NsL s 3 0 * NsL s 3 2 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sL_03 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s03 =
      wsL s 0 * NsL s 0 0 * NsL s 0 3 + wsL s 1 * NsL s 1 0 * NsL s 1 3 + wsL s 2 * NsL s 2 0
        * NsL s 2 3 + wsL s 3 * NsL s 3 0 * NsL s 3 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sL_04 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s04 =
      wsL s 0 * NsL s 0 0 * NsL s 0 4 + wsL s 1 * NsL s 1 0 * NsL s 1 4 + wsL s 2 * NsL s 2 0
        * NsL s 2 4 + wsL s 3 * NsL s 3 0 * NsL s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sL_11 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s11 =
      wsL s 0 * NsL s 0 1 * NsL s 0 1 + wsL s 1 * NsL s 1 1 * NsL s 1 1 + wsL s 2 * NsL s 2 1
        * NsL s 2 1 + wsL s 3 * NsL s 3 1 * NsL s 3 1 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sL_12 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s12 =
      wsL s 0 * NsL s 0 1 * NsL s 0 2 + wsL s 1 * NsL s 1 1 * NsL s 1 2 + wsL s 2 * NsL s 2 1
        * NsL s 2 2 + wsL s 3 * NsL s 3 1 * NsL s 3 2 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sL_13 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s13 =
      wsL s 0 * NsL s 0 1 * NsL s 0 3 + wsL s 1 * NsL s 1 1 * NsL s 1 3 + wsL s 2 * NsL s 2 1
        * NsL s 2 3 + wsL s 3 * NsL s 3 1 * NsL s 3 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sL_14 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s14 =
      wsL s 0 * NsL s 0 1 * NsL s 0 4 + wsL s 1 * NsL s 1 1 * NsL s 1 4 + wsL s 2 * NsL s 2 1
        * NsL s 2 4 + wsL s 3 * NsL s 3 1 * NsL s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sL_22 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s22 =
      wsL s 0 * NsL s 0 2 * NsL s 0 2 + wsL s 1 * NsL s 1 2 * NsL s 1 2 + wsL s 2 * NsL s 2 2
        * NsL s 2 2 + wsL s 3 * NsL s 3 2 * NsL s 3 2 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sL_23 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s23 =
      wsL s 0 * NsL s 0 2 * NsL s 0 3 + wsL s 1 * NsL s 1 2 * NsL s 1 3 + wsL s 2 * NsL s 2 2
        * NsL s 2 3 + wsL s 3 * NsL s 3 2 * NsL s 3 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sL_24 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s24 =
      wsL s 0 * NsL s 0 2 * NsL s 0 4 + wsL s 1 * NsL s 1 2 * NsL s 1 4 + wsL s 2 * NsL s 2 2
        * NsL s 2 4 + wsL s 3 * NsL s 3 2 * NsL s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sL_33 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s33 =
      wsL s 0 * NsL s 0 3 * NsL s 0 3 + wsL s 1 * NsL s 1 3 * NsL s 1 3 + wsL s 2 * NsL s 2 3
        * NsL s 2 3 + wsL s 3 * NsL s 3 3 * NsL s 3 3 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sL_34 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s34 =
      wsL s 0 * NsL s 0 3 * NsL s 0 4 + wsL s 1 * NsL s 1 3 * NsL s 1 4 + wsL s 2 * NsL s 2 3
        * NsL s 2 4 + wsL s 3 * NsL s 3 3 * NsL s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem sL_44 {s : ℝ} (hs : 0 ≤ s) :
    (certL (s + 4)).s44 =
      wsL s 0 * NsL s 0 4 * NsL s 0 4 + wsL s 1 * NsL s 1 4 * NsL s 1 4 + wsL s 2 * NsL s 2 4
        * NsL s 2 4 + wsL s 3 * NsL s 3 4 * NsL s 3 4 := by
  have h1 : s + 4 - 1 = s + 3 := by ring
  have h2 : s + 4 - 2 = s + 2 := by ring
  have h3 : s + 4 - 3 = s + 1 := by ring
  simp only [certL, wsL, NsL, Matrix.cons_val, h1, h2, h3]
  field_simp
  ring

theorem certL_nonneg {s : ℝ} (hs : 0 ≤ s) : (certL (s + 4)).Nonneg where
  G := by
    refine ⟨2, wgL s, NgL s, wgL_nonneg hs, fun i j => ?_⟩
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact gL_00 hs
    · exact gL_01 hs
    · exact (gL_01 hs).trans (by ring)
    · exact gL_11 hs
  H := by
    refine ⟨2, whL s, NhL s, whL_nonneg hs, fun i j => ?_⟩
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · exact hL_00 hs
    · exact hL_01 hs
    · exact (hL_01 hs).trans (by ring)
    · exact hL_11 hs
  T := by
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
  S := by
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
  r0 := by
    have h : 0 ≤ s + 4 - 3 := by linarith
    have h' : 0 ≤ 2 * (s + 4) ^ 2 - 14 * (s + 4) + 25 := by nlinarith [sq_nonneg (2 * s + 1)]
    simp only [certL]
    positivity
  r1 := by
    have h : 0 ≤ s + 4 - 3 := by linarith
    have h' : 0 ≤ 2 * (s + 4) ^ 2 - 14 * (s + 4) + 25 := by nlinarith [sq_nonneg (2 * s + 1)]
    simp only [certL]
    positivity

end AutoMath.RechtRe4
