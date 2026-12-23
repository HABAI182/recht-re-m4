module

public import AutoMath.RechtReL7Core.Defs

/-!
# Executable definitions for products of length two

`coefZ C w` is the coefficient of the word `w` in the right-hand side of the identity
`Q (n (n - 1) - W) = ∑ S(u, v) u* v + ∑ k, ∑ A(k; u, v) u* A k v + ∑ T(u, v) u* (n ^ 2 - T) v +
  ∑ P(u, v) u* (c - q P) v`.
The four kernels are given by families of features. No table of kernel values is used: every pair of
words occurs in the coefficient of one word only.

This module does not import Mathlib.
-/

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

variable {β : Type _} [DecidableEq β]

/-- The different letters of a word. -/
def letters : List β → List β
  | [] => []
  | x :: u => if x ∈ u then letters u else x :: letters u

/-- The sum of the polynomials `f x` over a list. -/
def sumZ {α : Type _} (f : α → ZPoly) : List α → ZPoly
  | [] => []
  | x :: l => ZPoly.add (f x) (sumZ f l)

/-- The data of a certificate. All polynomials are in the variable `s = n - n₀`. -/
structure Cert where
  /-- The number at which the variable `s` vanishes. -/
  n₀ : Int
  /-- The families of the kernel `S` without marked letters. -/
  S₀ : List Fam
  /-- The families of the kernel `S` with one marked letter, over which the sum is taken. -/
  S₁ : List Fam
  /-- The families of the kernel `S` with two marked letters, over which the sum is taken. -/
  S₂ : List Fam
  /-- The families of the kernel `A`. -/
  A : List Fam
  /-- The families of the kernel `T`. -/
  T : List Fam
  /-- The families of the kernel `P`. -/
  P : List Fam
  /-- The greatest word length for `S`. -/
  LS : Nat
  /-- The greatest word length for `A`. -/
  LA : Nat
  /-- The greatest word length for `T`. -/
  LT : Nat
  /-- The greatest word length for `P`. -/
  LP : Nat
  /-- The polynomial `n ^ 2`. -/
  sq : ZPoly
  /-- The upper bound for `q P`. -/
  cut : ZPoly
  /-- The factor `q`. -/
  q : Int
  /-- The common denominator. -/
  Q : ZPoly
  /-- The polynomial `Q n (n - 1)`. -/
  Q₀ : ZPoly

/-- The kernel `S`. -/
def kerS (C : Cert) (u v : List β) : ZPoly :=
  ZPoly.add (starRHS C.n₀ [] u v C.S₀) (ZPoly.add
    (sumZ (fun x => starRHS (C.n₀ - 1) [x] u v C.S₁) (letters u))
    (sumZ (fun x => sumZ (fun y => if x = y then [] else starRHS (C.n₀ - 2) [x, y] u v C.S₂)
      (letters u)) (letters u)))

/-- The contribution of a cut with a letter in the middle. -/
def cutA (C : Cert) (u : List β) : List β → ZPoly
  | x :: v => gate C.LA u v (starRHS (C.n₀ - 1) [x] u v C.A)
  | [] => []

/-- The contribution of a cut with a word `x y y x` in the middle. -/
def cutT (C : Cert) (u : List β) : List β → ZPoly
  | x :: y :: z :: t :: v => if x = t ∧ y = z then gate C.LT u v (starRHS C.n₀ [] u v C.T) else []
  | _ => []

/-- The contribution of a cut with a word `x x` in the middle. -/
def cutP (C : Cert) (u : List β) : List β → ZPoly
  | x :: y :: v => if x = y then gate C.LP u v (starRHS C.n₀ [] u v C.P) else []
  | _ => []

/-- The contribution of the cut in front of `v` with reversed left part `u`. -/
def cutZ (C : Cert) (u v : List β) : ZPoly :=
  ZPoly.add (gate C.LS u v (kerS C u v)) (ZPoly.add (cutA C u v) (ZPoly.add
    (ZPoly.add (ZPoly.mul C.sq (gate C.LT u v (starRHS C.n₀ [] u v C.T)))
      (ZPoly.smul (-1) (cutT C u v)))
    (ZPoly.add (ZPoly.mul C.cut (gate C.LP u v (starRHS C.n₀ [] u v C.P)))
      (ZPoly.smul (Int.neg C.q) (cutP C u v)))))

/-- The coefficient of a word. -/
def coefZ (C : Cert) (w : List β) : ZPoly :=
  sumZ (fun i => cutZ C (w.take i).reverse (w.drop i)) (List.range (w.length + 1))

/-- The coefficients of `Q (n (n - 1) - W)` at a label string. -/
def targetZ (C : Cert) (w : List Nat) : ZPoly :=
  if w = [] then C.Q₀ else if w = [0, 1, 1, 0] then ZPoly.smul (-1) C.Q else []

/-- The word identity at a label string, as an identity of polynomials. -/
def chkPoly (C : Cert) (w : List Nat) : Bool := ZPoly.eqv (coefZ C w) (targetZ C w)

/-- The word identity at a label string at the point `s = 0`. -/
def chkPoint (C : Cert) (w : List Nat) : Bool :=
  (coefZ C w).headD 0 == (targetZ C w).headD 0

/-- The check of all label strings with the prefix `w` and `L` more letters, when `k` labels are in
use. -/
def walk (chk : List Nat → Bool) : Nat → Nat → List Nat → Bool
  | 0, _, w => chk w
  | L + 1, k, w => (List.range (k + 1)).all fun x =>
      walk chk L (if x < k then k else k + 1) (w ++ [x])

end AutoMath.WeakVarK2Pos
