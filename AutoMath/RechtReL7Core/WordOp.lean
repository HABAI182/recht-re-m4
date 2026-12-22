module

public import Mathlib.Data.Set.Finite.List
public import AutoMath.RechtReL7Core.RGS
public import AutoMath.RechtReL7Core.SDD

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Words in matrices

`wordOp A w` is the product of the matrices `A i` along the word `w`. Sums over words with
coefficients that depend only on the pattern are sums over restricted growth strings.
-/

@[expose] public section

open Finset
open scoped ComplexOrder Matrix

namespace AutoMath.RechtReL7Core

variable {γ : Type*} [Fintype γ] {d : ℕ}

/-- The words of length at most `L`. -/
noncomputable def words (γ : Type*) [Fintype γ] (L : ℕ) : Finset (List γ) :=
  (List.finite_length_le γ L).toFinset

@[simp] theorem mem_words {L : ℕ} {w : List γ} : w ∈ words γ L ↔ w.length ≤ L := by
  simp [words]

omit [Fintype γ] in
/-- The product of the matrices along a word. -/
def wordOp (A : γ → Mat d) (w : List γ) : Mat d := (w.map A).prod

section

omit [Fintype γ]

@[simp] theorem wordOp_nil (A : γ → Mat d) : wordOp A [] = 1 := rfl

theorem wordOp_cons (A : γ → Mat d) (x : γ) (w : List γ) :
    wordOp A (x :: w) = A x * wordOp A w := by
  rw [wordOp, List.map_cons, List.prod_cons, wordOp]

theorem wordOp_append (A : γ → Mat d) (u v : List γ) :
    wordOp A (u ++ v) = wordOp A u * wordOp A v := by
  rw [wordOp, List.map_append, List.prod_append, wordOp, wordOp]

/-- For Hermitian matrices the adjoint of a word is the reversed word. -/
theorem conjTranspose_wordOp {A : γ → Mat d} (hA : ∀ i, (A i)ᴴ = A i) :
    ∀ w : List γ, (wordOp A w)ᴴ = wordOp A w.reverse
  | [] => by simp
  | x :: w => by
    rw [wordOp_cons, Matrix.conjTranspose_mul, conjTranspose_wordOp hA w, hA, List.reverse_cons,
      wordOp_append, wordOp_cons, wordOp_nil, mul_one]

theorem wordOp_smul (r : ℝ) (A : γ → Mat d) :
    ∀ w : List γ, wordOp (fun i => r • A i) w = r ^ w.length • wordOp A w
  | [] => by simp
  | x :: w => by
    rw [wordOp_cons, wordOp_cons, wordOp_smul r A w, List.length_cons, smul_mul_smul_comm,
      pow_succ']

end

variable [DecidableEq γ]

/-- The sum of all words of length at most `L` with the pattern `ρ`. -/
noncomputable def patSum (A : γ → Mat d) (L : ℕ) (ρ : List ℕ) : Mat d :=
  ∑ w ∈ words γ L with canonFrom [] w = ρ, wordOp A w

/-- The restricted growth strings of length at most `L`. -/
def allRGSLe (L : ℕ) : Finset (List ℕ) :=
  (Finset.range (L + 1)).biUnion fun l => (allRGS l).toFinset

/-- A sum over words whose coefficients depend only on the pattern is a sum over patterns. -/
theorem expand_by_pattern (A : γ → Mat d) (L : ℕ) (f : List ℕ → ℝ) :
    ∑ w ∈ words γ L, f (canonFrom [] w) • wordOp A w =
      ∑ ρ ∈ allRGSLe L, f ρ • patSum A L ρ := by
  have hm : ∀ w ∈ words γ L, canonFrom [] w ∈ allRGSLe L := by
    intro w hw
    rw [allRGSLe, mem_biUnion]
    exact ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_words.mp hw)),
      List.mem_toFinset.mpr (canonFrom_mem w [])⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun ρ _ => ?_
  rw [patSum, smul_sum]
  exact sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2]

end AutoMath.RechtReL7Core
