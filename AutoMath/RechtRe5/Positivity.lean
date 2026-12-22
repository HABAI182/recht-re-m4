module

public import AutoMath.RechtRe5.PositivityUpperT
public import AutoMath.RechtRe5.PositivityUpperS
public import AutoMath.RechtRe5.PositivityLowerT
public import AutoMath.RechtRe5.PositivityLowerS

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Positivity of the certificates for products of length five

The four Gram matrices of each certificate are positive semidefinite and the two weights of the pair
terms are nonnegative, for `n = s + 6` and `0 ≤ s`.
-/

@[expose] public section

namespace AutoMath.RechtRe5

open RechtRe4 (Cert.Nonneg)

theorem certU5_nonneg {s : ℝ} (hs : 0 ≤ s) : (certU5 (s + 6)).Nonneg where
  G := gU_isGram hs
  H := hU_isGram hs
  T := tU_isGram hs
  S := sU_isGram hs
  r0 := by
    have h : 0 ≤ s + 6 - 3 := by linarith
    have h' : 0 ≤ (s + 6) ^ 2 - 11 * (s + 6) + 33 := by nlinarith
    simp only [certU5]
    positivity
  r1 := by
    have h : 0 ≤ s + 6 - 3 := by linarith
    have h' : 0 ≤ 7 * (s + 6) ^ 2 - 85 * (s + 6) + 264 := by nlinarith [sq_nonneg (s - 1)]
    simp only [certU5]
    positivity

theorem certL5_nonneg {s : ℝ} (hs : 0 ≤ s) : (certL5 (s + 6)).Nonneg where
  G := gL_isGram hs
  H := hL_isGram hs
  T := tL_isGram hs
  S := sL_isGram hs
  r0 := by
    have h : 0 ≤ s + 6 - 3 := by linarith
    have h' : 0 ≤ 2 * (s + 6) ^ 2 - 18 * (s + 6) + 41 := by nlinarith
    simp only [certL5]
    positivity
  r1 := by
    have h : 0 ≤ s + 6 - 3 := by linarith
    have h' : 0 ≤ 9 * (s + 6) ^ 2 - 75 * (s + 6) + 164 := by nlinarith
    simp only [certL5]
    positivity

end AutoMath.RechtRe5
