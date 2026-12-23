module

public import AutoMath.RechtReL7Core.Defs

/-!
# Executable definitions for words without repeated letters

The kernels of the certificates for `m = 8` live on words of length at most four without repeated
letters. With the families of `RechtReL7Core` the check of the frame identity would run over all
pairs of terms of two features, up to `24 * 24` for four pairs. Here the products of the features
are summed once and for all: on the words `u`, `v` the sum over all shapes of size `c` is
`∑ i j τ, X i j τ * g (u at slot i) (v at slot j, permuted by τ)`, where `g` is the Gram polynomial
of two position lists. The table `X` is compared with the positive matrices by `convRow`, and with
the kernel by `starPre`.

This module does not import Mathlib. The meaning of the checks is proved in the other modules.
-/

@[expose] public section

namespace AutoMath.RechtReP0Core

open AutoMath.RechtReL7Core

/-! ### Lists of natural numbers -/

/-- Equality of lists. -/
def eqL : List Nat → List Nat → Bool
  | [], [] => true
  | a :: u, b :: v => bif Nat.beq a b then eqL u v else false
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Membership in a list. -/
def memL (x : Nat) : List Nat → Bool
  | [] => false
  | y :: v => bif Nat.beq x y then true else memL x v

/-- The function `gramQ` on lists of natural numbers. -/
def gramL : List Nat → List Nat → Option Nat
  | [], [] => some 0
  | x :: X, y :: Y => bif memL x Y then none else bif memL y X then none else
      match gramL X Y with
      | none => none
      | some q => some (bif Nat.beq x y then q else Nat.succ q)
  | [], _ :: _ => none
  | _ :: _, [] => none

/-! ### The frame identity -/

/-- A slot: the label string of a word and a list of positions in it. -/
abbrev Slot := List Nat × List Nat

/-- One level: all shapes with the same number `c` of pairs. -/
structure Lev where
  /-- The number of pairs in a frame. -/
  c : Nat
  /-- The slots. -/
  slots : List Slot
  /-- The permutations of `0, …, c - 1` as position lists. -/
  perms : List (List Nat)
  /-- A common factor. -/
  F : ZPoly
  /-- One polynomial for every two slots and every permutation. -/
  X : List (List (List ZPoly))

/-- Add `x` to the entry with number `q`. -/
def addAt (x : ZPoly) : Nat → List ZPoly → List ZPoly
  | _, [] => []
  | 0, p :: ps => ZPoly.add x p :: ps
  | q + 1, p :: ps => p :: addAt x q ps

/-- Sort the polynomials of one pair of slots by the value of `gramL`. -/
def cellAcc (X Y : List Nat) : List (List Nat) → List ZPoly → List ZPoly → List ZPoly
  | τ :: ps, x :: xs, acc => match gramL X (pick Y τ) with
    | none => cellAcc X Y ps xs acc
    | some q => cellAcc X Y ps xs (addAt x q acc)
  | [], _, acc => acc
  | _ :: _, [], acc => acc

/-- The same for one slot on the left and all slots on the right. -/
def rowAcc (pv v X : List Nat) (ps : List (List Nat)) :
    List Slot → List (List ZPoly) → List ZPoly → List ZPoly
  | g :: gs, x :: xs, acc => rowAcc pv v X ps gs xs
      (bif eqL g.1 pv then cellAcc X (pick v g.2) ps x acc else acc)
  | [], _, acc => acc
  | _ :: _, [], acc => acc

/-- The same for all pairs of slots. -/
def matAcc (pu pv u v : List Nat) (ps : List (List Nat)) (gs : List Slot) :
    List Slot → List (List (List ZPoly)) → List ZPoly → List ZPoly
  | f :: fs, r :: rs, acc => matAcc pu pv u v ps gs fs rs
      (bif eqL f.1 pu then rowAcc pv v (pick u f.2) ps gs r acc else acc)
  | [], _, acc => acc
  | _ :: _, [], acc => acc

/-- The Gram polynomial of two position lists of length `c` that differ at `q` places. -/
def gramP (a : Int) (c q : Nat) : ZPoly :=
  ZPoly.smul (Int.mul (sgn q) (Int.ofNat (Nat.pow 2 c)))
    (ZPoly.ffact (a - Int.ofNat (c + q)) (c - q))

/-- The combination of the sorted sums with the Gram polynomials. -/
def gsum (a : Int) (c : Nat) : Nat → List ZPoly → ZPoly
  | _, [] => []
  | q, p :: ps => ZPoly.add (ZPoly.mul (gramP a c q) p) (gsum a c (q + 1) ps)

/-- The right-hand side of the frame identity. -/
def levRHS (a : Int) (pu pv u v : List Nat) : List Lev → ZPoly
  | [] => []
  | l :: ls => ZPoly.add
      (ZPoly.mul l.F (gsum a l.c 0
        (matAcc pu pv u v l.perms l.slots l.slots l.X (List.replicate (l.c + 1) []))))
      (levRHS a pu pv u v ls)

/-- The frame identity at one pair of label strings. -/
def starAt (t : IntTree) (D : ZPoly) (ls : List Lev) (n₀ : Int) (h : Nat) (u v : List Nat) : Bool :=
  ZPoly.eqv (ZPoly.mul D (kval t (List.range h) u v))
    (levRHS (n₀ - Int.ofNat h) (canonFrom (List.range h) u) (canonFrom (List.range h) v) u v ls)

/-- The number of labels in use after a label string, when `k` labels were in use before. -/
def used : Nat → List Nat → Nat
  | k, [] => k
  | k, x :: w => used (if x < k then k else k + 1) w

/-- The frame identity for the first words in a list and all second words of length `j`. -/
def starPre (t : IntTree) (D : ZPoly) (ls : List Lev) (n₀ : Int) (h j : Nat)
    (us : List (List Nat)) : Bool :=
  us.all fun u => (rgsFrom j (used h u)).all fun v => starAt t D ls n₀ h u v

/-- The frame identity for one first word and all second words with a prefix in a list and `k` more
letters. -/
def starSuf (t : IntTree) (D : ZPoly) (ls : List Lev) (n₀ : Int) (h : Nat) (u : List Nat) (k : Nat)
    (ps : List (List Nat)) : Bool :=
  ps.all fun p => (rgsFrom k (used (used h u) p)).all fun w => starAt t D ls n₀ h u (p ++ w)

/-- The frame identity on all patterns of pairs of words of length at most `L`. -/
def StarP (t : IntTree) (D : ZPoly) (ls : List Lev) (n₀ : Int) (h L : Nat) : Prop :=
  ∀ i ≤ L, ∀ j ≤ L, starPre t D ls n₀ h j (rgsFrom i h) = true

/-! ### The word identity, cut by prefixes -/

/-- The word identity for all label strings with a prefix in a list and `k` more letters. -/
def wordsPre (t₀ t₁ : IntTree) (L m : Nat) (Q R : ZPoly) (k : Nat) (ps : List (List Nat)) : Bool :=
  ps.all fun p => (rgsFrom k (used 0 p)).all fun w =>
    ZPoly.eqv (coefZ t₀ t₁ L (p ++ w)) (targetZ m Q R (p ++ w))

/-! ### Shapes and their weights -/

/-- The part of a shape that does not depend on the certificate: elements of the group algebra of
the permutations of `0, …, c - 1`, and the sums `W a b τ` of their products. -/
structure Shape where
  /-- The number of pairs in a frame. -/
  c : Nat
  /-- Coefficients and permutations, given as position lists. -/
  gens : List (List (Int × List Nat))
  /-- The weights: one integer for every two elements and every permutation. -/
  W : List (List (List Int))

/-- The permutation that `r` induces when the positions are listed in the order `t`. -/
def relPos (c : Nat) (t r : List Nat) : List Nat :=
  (List.range c).map fun i => r.getD (t.idxOf i) 0

/-- Add an integer at the place of a permutation. -/
def addW (z : Int) (τ : List Nat) : List (List Nat) → List Int → List Int
  | p :: ps, w :: ws => bif eqL p τ then Int.add z w :: ws else w :: addW z τ ps ws
  | [], ws => ws
  | _ :: _, [] => []

/-- The weights of two elements of the group algebra. -/
def weightTab (c : Nat) (ps : List (List Nat)) (ga gb : List (Int × List Nat)) : List Int :=
  ga.foldr (fun t acc => gb.foldr (fun r acc =>
    addW (Int.mul t.1 r.1) (relPos c t.2 r.2) ps acc) acc) (ps.map fun _ => 0)

/-- The two position lists are related by the permutation `relPos c t r`, which is in the list. -/
def relOk (c : Nat) (ps : List (List Nat)) (t r : List Nat) : Bool :=
  ps.any (eqL · (relPos c t r)) &&
    (List.zip t r).isPerm (List.zip (List.range c) (relPos c t r))

/-- A list of `c` positions below `c`. -/
def posOk (c : Nat) (t : List Nat) : Bool := t.length == c && t.all fun i => Nat.blt i c

/-- All checks on a shape. -/
def Shape.ok (ps : List (List Nat)) (S : Shape) : Bool :=
  S.gens.all (fun g => g.all fun t => posOk S.c t.2) &&
    (List.range S.gens.length).all fun a => (List.range S.gens.length).all fun b =>
      ((S.gens.getD a []).all fun t => (S.gens.getD b []).all fun r => relOk S.c ps t.2 r.2) &&
        weightTab S.c ps (S.gens.getD a []) (S.gens.getD b []) == (S.W.getD a []).getD b []

/-- The slots are position lists of length `c` inside their label strings. -/
def slotsOk (c : Nat) (sl : List Slot) : Bool :=
  sl.all fun p => p.2.length == c && p.2.all fun i => Nat.blt i p.1.length

/-! ### The table of a level and the matrices of its shapes -/

/-- A shape with its scalar factor and its matrix. -/
structure Blk where
  /-- The shape. -/
  S : Shape
  /-- The scalar factor. -/
  E : ZPoly
  /-- The matrix. The row `i * f + a` belongs to the slot `i` and the group element `a`. -/
  M : PMat

/-- Sum of polynomials. -/
def rsum (n : Nat) (f : Nat → ZPoly) : ZPoly :=
  (List.range n).foldr (fun i p => ZPoly.add (f i) p) []

/-- The contribution of one shape to the table. -/
def Blk.cell (B : Blk) (i j k : Nat) : ZPoly :=
  rsum B.S.gens.length fun a => rsum B.S.gens.length fun b =>
    ZPoly.smul (((B.S.W.getD a []).getD b []).getD k 0)
      (pentry B.M (i * B.S.gens.length + a) (j * B.S.gens.length + b))

/-- The entry of the table that the shapes require. -/
def cellSum (Bs : List Blk) (i j k : Nat) : ZPoly :=
  Bs.foldr (fun B p => ZPoly.add (ZPoly.mul B.E (B.cell i j k)) p) []

/-- The entry of the table. -/
def Lev.x (l : Lev) (i j k : Nat) : ZPoly := ((l.X.getD i []).getD j []).getD k []

/-- One row of the table agrees with the matrices. -/
def convRow (l : Lev) (Bs : List Blk) (i : Nat) : Bool :=
  (List.range l.slots.length).all fun j => (List.range l.perms.length).all fun k =>
    ZPoly.eqv (l.x i j k) (cellSum Bs i j k)

/-- The table has the right size. -/
def Lev.size (l : Lev) : Bool :=
  l.X.length == l.slots.length && l.X.all fun r => r.length == l.slots.length &&
    r.all fun x => x.length == l.perms.length

/-! ### The families -/

/-- A feature: a slot and an element of the group algebra. -/
def mkFeat (p : Slot) (g : List (Int × List Nat)) : Feat :=
  ⟨p.1, g.map fun t => (t.1, pick p.2 t.2)⟩

/-- All features of a shape, in the order of the rows of its matrix. -/
def mkFeats (sl : List Slot) (gens : List (List (Int × List Nat))) : List Feat :=
  (List.range (sl.length * gens.length)).map fun k =>
    mkFeat (sl.getD (k / gens.length) ([], [])) (gens.getD (k % gens.length) [])

/-- The family of a shape, in the sense of `RechtReL7Core`. -/
def Blk.fam (l : Lev) (B : Blk) : Fam :=
  ⟨l.c, mkFeats l.slots B.S.gens, ZPoly.mul l.F B.E, B.M⟩

end AutoMath.RechtReP0Core
