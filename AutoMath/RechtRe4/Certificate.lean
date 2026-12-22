module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The certificate

Exact Gram matrix entries, as rational functions of `n`, for the upper bound (`certU`) and the lower
bound (`certL`) of the fourth-order Recht–Ré inequality. The letters `g`, `h` belong to the slack
variable `1 - ∑ i, A i`, the letters `t`, `s` to each `A k`; `r0` and `r1` are the weights of the
pair terms.
-/

@[expose] public section

namespace AutoMath.RechtRe4

/-- The entries of the Gram matrices. -/
structure Cert where
  (g00 g01 g11 h00 h01 h11 r0 : ℝ)
  (t00 t01 t02 t03 t04 t11 t12 t13 t14 t22 t23 t24 t33 t34 t44 : ℝ)
  (s00 s01 s02 s03 s04 s11 s12 s13 s14 s22 s23 s24 s33 s34 s44 r1 : ℝ)

namespace Cert

/-- The trivial block of the slack variable. -/
def G (c : Cert) : Fin 2 → Fin 2 → ℝ := ![![c.g00, c.g01], ![c.g01, c.g11]]

/-- The standard block of the slack variable. -/
def H (c : Cert) : Fin 2 → Fin 2 → ℝ := ![![c.h00, c.h01], ![c.h01, c.h11]]

/-- The trivial block of the variables `A k`. -/
def T (c : Cert) : Fin 5 → Fin 5 → ℝ :=
  ![![c.t00, c.t01, c.t02, c.t03, c.t04], ![c.t01, c.t11, c.t12, c.t13, c.t14],
    ![c.t02, c.t12, c.t22, c.t23, c.t24], ![c.t03, c.t13, c.t23, c.t33, c.t34],
    ![c.t04, c.t14, c.t24, c.t34, c.t44]]

/-- The standard block of the variables `A k`. -/
def S (c : Cert) : Fin 5 → Fin 5 → ℝ :=
  ![![c.s00, c.s01, c.s02, c.s03, c.s04], ![c.s01, c.s11, c.s12, c.s13, c.s14],
    ![c.s02, c.s12, c.s22, c.s23, c.s24], ![c.s03, c.s13, c.s23, c.s33, c.s34],
    ![c.s04, c.s14, c.s24, c.s34, c.s44]]

end Cert

/-- The certificate for the upper bound. -/
noncomputable def certU (n : ℝ) : Cert where
  g00 := (n - 3) * (n - 2) * (n - 1) / n ^ 3
  g01 := (n ^ 2 - 6 * n + 11) / (2 * n ^ 2)
  g11 := (2 * n - 7) / n
  h00 := 3 * n - 11
  h01 := (n - 2) * (n ^ 3 + n ^ 2 - 20 * n + 10) / (2 * n ^ 3)
  h11 := 2 * (n - 1) * (3 * n ^ 3 - 11 * n ^ 2 + 25 * n - 10) / n ^ 3
  t00 := (n - 3) * (n - 2) * (n - 1) / n ^ 2
  t01 := -(n ^ 2 - 6 * n + 11) / (2 * n)
  t02 := (n ^ 2 - 6 * n + 11) / (2 * n)
  t03 := -(2 * n - 5) * (2 * n - 3) / (2 * n)
  t04 := -(n ^ 3 - 7 * n ^ 2 + 11 * n - 4) / (2 * n * (n - 2))
  t11 := 2 * (n - 3) * (n - 2) / (n - 1)
  t12 := -(5 * n ^ 2 - 24 * n + 25) / (2 * (n - 1))
  t13 := (2 * n + 1) / (2 * (n - 1))
  t14 := -(3 * n ^ 3 - 19 * n ^ 2 + 39 * n - 24) / (2 * (n - 2) * (n - 1))
  t22 := (5 * n ^ 2 - 24 * n + 25) / (n - 1)
  t23 := (5 * n ^ 5 - 43 * n ^ 4 + 110 * n ^ 3 - 144 * n ^ 2 + 120 * n - 40) /
      (2 * n ^ 2 * (n - 1) ^ 2)
  t24 := (4 * n ^ 5 - 29 * n ^ 4 + 75 * n ^ 3 - 72 * n ^ 2 + 50 * n - 20) /
      (2 * n ^ 2 * (n - 1) ^ 2)
  t33 := (8 * n ^ 5 - 52 * n ^ 4 + 155 * n ^ 3 - 239 * n ^ 2 + 160 * n - 40) /
      (n ^ 2 * (n - 1) ^ 2)
  t34 := (4 * n ^ 5 - 35 * n ^ 4 + 109 * n ^ 3 - 216 * n ^ 2 + 190 * n - 60) /
      (2 * n ^ 2 * (n - 1) ^ 2)
  t44 := (2 * n ^ 3 - 7 * n ^ 2 + 10 * n - 20) / n ^ 2
  s00 := (3 * n ^ 3 - 17 * n ^ 2 + 36 * n - 26) / n
  s01 := -(5 * n ^ 4 - 29 * n ^ 3 + 65 * n ^ 2 - 60 * n + 20) / n ^ 2
  s02 := -(7 * n ^ 2 - 42 * n + 62) / 2
  s03 := -n ^ 2 + 10 * n - 19
  s04 := -(5 * n ^ 4 - 36 * n ^ 3 + 106 * n ^ 2 - 120 * n + 40) / (2 * n ^ 2)
  s11 := 2 * (5 * n ^ 4 - 29 * n ^ 3 + 65 * n ^ 2 - 60 * n + 20) / n ^ 2
  s12 := (9 * n ^ 5 - 59 * n ^ 4 + 100 * n ^ 3 + 22 * n ^ 2 - 120 * n + 40) /
      (2 * n ^ 2 * (n - 1))
  s13 := (n ^ 5 - 11 * n ^ 4 + 12 * n ^ 3 + 70 * n ^ 2 - 120 * n + 40) / (2 * n ^ 2 * (n - 1))
  s14 := 2 * (3 * n ^ 4 - 19 * n ^ 3 + 53 * n ^ 2 - 60 * n + 20) / n ^ 2
  s22 := (7 * n ^ 3 - 45 * n ^ 2 + 82 * n - 36) / (n - 1)
  s23 := (3 * n ^ 3 - 21 * n ^ 2 + 38 * n - 12) / (n - 1)
  s24 := (n ^ 5 - 11 * n ^ 4 + 12 * n ^ 3 + 70 * n ^ 2 - 120 * n + 40) / (2 * n ^ 2 * (n - 1))
  s33 := (3 * n ^ 3 - 17 * n ^ 2 + 26 * n - 4) / (n - 1)
  s34 := (n ^ 5 - 3 * n ^ 4 - 12 * n ^ 3 + 86 * n ^ 2 - 120 * n + 40) / (2 * n ^ 2 * (n - 1))
  s44 := 2 * (3 * n ^ 4 - 17 * n ^ 3 + 49 * n ^ 2 - 60 * n + 20) / n ^ 2
  r0 := 2 * (n - 3) / n
  r1 := 2 * (n - 3)

/-- The certificate for the lower bound. -/
noncomputable def certL (n : ℝ) : Cert where
  g00 := (n - 3) * (n - 2) * (n - 1) / n ^ 3
  g01 := (9 * n ^ 2 - 137) / (16 * n ^ 2)
  g11 := (8 * n - 27) / (8 * n)
  h00 := (11 * n - 32) / 8
  h01 := -(n ^ 2 + 56 * n - 288) / (8 * n)
  h11 := (83 * n ^ 3 - 252 * n ^ 2 - 60 * n - 212) / (8 * n ^ 2)
  t00 := (n - 3) * (n - 2) * (n - 1) / n ^ 2
  t01 := -(9 * n ^ 2 - 137) / (16 * n)
  t02 := (9 * n ^ 2 - 137) / (16 * n)
  t03 := -(44 * n ^ 2 - 187 * n + 139) / (16 * n)
  t04 := 1 / 4
  t11 := (9 * n ^ 2 + 40 * n - 276) / (8 * n)
  t12 := -(19 * n ^ 5 - 95 * n ^ 4 + 330 * n ^ 3 - 999 * n ^ 2 + 516 * n - 212) /
      (16 * n ^ 2 * (n - 1) ^ 2)
  t13 := (2 * n ^ 5 - 7 * n ^ 4 + 396 * n ^ 3 - 2903 * n ^ 2 + 5056 * n + 636) /
      (16 * n ^ 2 * (n - 3) * (n - 1))
  t14 :=
      (12 * n ^ 6 - 102 * n ^ 5 + 113 * n ^ 4 + 1373 * n ^ 3 - 4446 * n ^ 2 + 2660 * n + 1272) /
        (16 * n ^ 2 * (n - 3) * (n - 2) * (n - 1) ^ 2)
  t22 := (19 * n ^ 5 - 95 * n ^ 4 + 330 * n ^ 3 - 999 * n ^ 2 + 516 * n - 212) /
      (8 * n ^ 2 * (n - 1) ^ 2)
  t23 := (7 * n ^ 5 - 191 * n ^ 4 + 838 * n ^ 3 - 939 * n ^ 2 + 728 * n - 212) /
      (8 * n ^ 2 * (n - 1) ^ 2)
  t24 := (8 * n ^ 5 - 53 * n ^ 4 + 242 * n ^ 3 - 711 * n ^ 2 + 516 * n - 212) /
      (8 * n ^ 2 * (n - 1) ^ 2)
  t33 := (91 * n ^ 5 - 459 * n ^ 4 + 710 * n ^ 3 - 1091 * n ^ 2 + 940 * n - 212) /
      (8 * n ^ 2 * (n - 1) ^ 2)
  t34 := (8 * n ^ 5 - 125 * n ^ 4 + 462 * n ^ 3 - 651 * n ^ 2 + 728 * n - 212) /
      (8 * n ^ 2 * (n - 1) ^ 2)
  t44 := (8 * n ^ 3 - 27 * n ^ 2 + 92 * n - 212) / (8 * n ^ 2)
  s00 := (n - 2) * (n - 1) * (44 * n - 139) / (8 * n)
  s01 := -(147 * n ^ 4 - 930 * n ^ 3 + 1692 * n ^ 2 - 892 * n + 424) / (16 * n * (n - 1))
  s02 := -(9 * n ^ 4 - 113 * n ^ 3 + 532 * n ^ 2 - 1102 * n + 852) / (2 * n * (n - 3))
  s03 := -(n ^ 3 - 20 * n ^ 2 + 103 * n - 142) / n
  s04 := -(91 * n ^ 5 - 779 * n ^ 4 + 2298 * n ^ 3 - 2720 * n ^ 2 + 1500 * n - 1272) /
      (16 * n * (n - 3) * (n - 1))
  s11 := (147 * n ^ 4 - 930 * n ^ 3 + 1692 * n ^ 2 - 892 * n + 424) / (8 * n * (n - 1))
  s12 := (63 * n ^ 3 - 566 * n ^ 2 + 1648 * n - 1376) / (8 * (n - 1))
  s13 := -(n - 4) * (n ^ 3 + 119 * n ^ 2 - 598 * n + 632) / (8 * (n - 3) * (n - 1))
  s14 := (83 * n ^ 5 - 731 * n ^ 4 + 2210 * n ^ 3 - 2672 * n ^ 2 + 1500 * n - 1272) /
      (8 * n * (n - 3) * (n - 1))
  s22 := (75 * n ^ 3 - 566 * n ^ 2 + 1312 * n - 800) / (8 * (n - 1))
  s23 := (n - 4) * (11 * n ^ 3 - 107 * n ^ 2 + 310 * n - 200) / (8 * (n - 3) * (n - 1))
  s24 := -(n - 4) * (n ^ 3 + 119 * n ^ 2 - 598 * n + 632) / (8 * (n - 3) * (n - 1))
  s33 := (11 * n ^ 5 - 120 * n ^ 4 + 551 * n ^ 3 - 1382 * n ^ 2 + 1824 * n - 800) /
      (8 * (n - 3) ^ 2 * (n - 1))
  s34 := -(n ^ 5 + 48 * n ^ 4 - 779 * n ^ 3 + 3974 * n ^ 2 - 8304 * n + 5984) /
      (8 * (n - 3) ^ 2 * (n - 1))
  s44 :=
      (83 * n ^ 6 - 916 * n ^ 5 + 3763 * n ^ 4 - 7030 * n ^ 3 + 6220 * n ^ 2 - 4172 * n + 3816) /
        (8 * n * (n - 3) ^ 2 * (n - 1))
  r0 := 2 * (2 * n ^ 2 - 14 * n + 25) / (n * (n - 3))
  r1 := 2 * (2 * n ^ 2 - 14 * n + 25) / (n - 3)

end AutoMath.RechtRe4
