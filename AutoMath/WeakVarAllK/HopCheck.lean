module

public import AutoMath.WeakVarAllK.RowCheck

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The integer check for the hop chain

The squared norm of the average over independent letters for the chain with `L` hops is bounded by
a recursion for `L + 2` weights. All weights are rounded up to multiples of `1 / 10 ^ 15`. The last
weight is scaled by `2 P`, where `P = (3375 + L (4 L + 1)) 100 ^ L L!² / 1500`.
-/

@[expose] public section

open Finset

namespace AutoMath.WeakVarAllK

/-- `1500 P`. -/
def chainP (L : ℕ) : ℕ :=
  (3375 + L * (4 * L + 1)) * 100 ^ L * (L.factorial * L.factorial)

/-- One step for the weights of the chain, starting at position `i`. The last argument `f`
receives the new weights and the old weight of the last position. -/
def hopStep (z : ℕ) : (ys : List ℕ) → (i c y : ℕ) → (f : List ℕ → ℕ → Bool) → Bool
  | [], _, c, y, f => forceN (c + (y / 2 ^ 18 + 1) + z) fun a => f [a] y
  | y' :: ys, i, c, y, f =>
    forceN ((25 * y + 16 * y') / (1600 * (i + 1) ^ 2) + 1 + c) fun a =>
      forceN (16 * (25 * y + 16 * y') / (40000 * (i + 1) ^ 2) + 1) fun c' =>
        hopStep z ys (i + 1) c' y' fun l e => f (a :: l) e

/-- The final comparison. -/
def hopFin (p : ℕ) (y : ℕ) (ys : List ℕ) (z : ℕ) : Bool :=
  (y :: ys).all (fun a => Nat.ble a (9 * 10 ^ 14)) && Nat.ble (30 * z) (36 * 10 ^ 12 * p)

/-- `k` steps followed by the final comparison. -/
def hopLoop (p : ℕ) : (k : ℕ) → (y : ℕ) → (ys : List ℕ) → (z : ℕ) → Bool
  | 0, y, ys, z => hopFin p y ys z
  | k + 1, y, ys, z => hopStep z ys 0 0 y fun l e =>
    forceN ((z * 2 ^ 18 + e) / 2 ^ 36 + 1) fun z' =>
      match l with
      | [] => false
      | a :: l => hopLoop p k a l z'

/-- The check for the chain with `L` hops. -/
def chainOk (L : ℕ) : Bool :=
  forceN (chainP L) fun p => Nat.ble (2 ^ 39 * (p * p)) (1500 ^ 2 * 2 ^ (31 * (L + 2))) &&
    hopLoop p (L + 2) (10 ^ 15) (List.replicate L (10 ^ 15)) (4 * 10 ^ 12 * p / 3 + 1)

set_option Elab.async false

theorem chain_0 : ((List.range 30).all fun i => chainOk i) = true := by decide +kernel

theorem chain_1 : ((List.range 10).all fun i => chainOk (30 + i)) = true := by decide +kernel

theorem chain_2 : ((List.range 10).all fun i => chainOk (40 + i)) = true := by decide +kernel

theorem chain_3 : ((List.range 9).all fun i => chainOk (50 + i)) = true := by decide +kernel

theorem chainOk_all {L : ℕ} (h : L ≤ 58) : chainOk L = true := by
  rcases Nat.lt_or_ge L 30 with h0 | h0
  · exact List.all_eq_true.mp chain_0 L (List.mem_range.mpr h0)
  rcases Nat.lt_or_ge L 40 with h1 | h1
  · have := List.all_eq_true.mp chain_1 (L - 30) (List.mem_range.mpr (by omega))
    rwa [show 30 + (L - 30) = L by omega] at this
  rcases Nat.lt_or_ge L 50 with h2 | h2
  · have := List.all_eq_true.mp chain_2 (L - 40) (List.mem_range.mpr (by omega))
    rwa [show 40 + (L - 40) = L by omega] at this
  · have := List.all_eq_true.mp chain_3 (L - 50) (List.mem_range.mpr (by omega))
    rwa [show 50 + (L - 50) = L by omega] at this

end AutoMath.WeakVarAllK
