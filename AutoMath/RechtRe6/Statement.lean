module

public import Mathlib.Analysis.CStarAlgebra.Matrix

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The Recht–Ré noncommutative arithmetic–geometric mean inequality, products of length six

This is the first of the two inequalities in the conjecture "Operator Inequality of Noncommutative
Arithmetic and Geometric Means" of B. Recht and C. Ré, arXiv:1202.4184, for products of length
`k = 6`: the norm of the average `W` of `A i₁ * A i₂ * ⋯ * A i₆` over pairwise distinct indices is
at most `r = ‖P‖ ^ 6`, where `P` is the average of the `A i`. As `P` is positive semidefinite, `r`
is also the norm of `P ^ 6`.

The matrix `W` is Hermitian, so the inequality consists of a lower bound `-r ≤ W` and an upper bound
`W ≤ r`. The target is the exact range of `n` for the inequality and for both bounds:

* the inequality and the lower bound hold for all `n ≥ 8`; they fail for `n = 6` in every dimension
  `d ≥ 2` and for `n = 7` in every dimension `d ≥ 7`;
* the upper bound holds for all `n ≥ 7` and fails for `n = 6` in every dimension `d ≥ 3`.

Nothing is claimed for `n = 7` and `2 ≤ d ≤ 6`, nor for the upper bound with `n = 6` and `d = 2`.
For `n < 6` there are no six distinct indices; then the sum is empty and `W = 0`.

The norm `‖·‖` on `Matrix (Fin d) (Fin d) ℂ` is the operator norm induced by the Euclidean norm
on `ℂ ^ d`. It is Mathlib's scoped instance `Matrix.Norms.L2Operator`; see `norm_eq_opNorm`.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.RechtRe6

/-- The average of `A t(0) * A t(1) * ⋯ * A t(5)` over all sextuples `t` of pairwise distinct
indices. It is meant for `n ≥ 6`, where the number `n (n - 1) ⋯ (n - 5)` of such sextuples is
nonzero. -/
noncomputable def avgDistinct6 (n d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((n.descFactorial 6 : ℝ)⁻¹) •
    ∑ t : Fin 6 → Fin n with Function.Injective t, (List.ofFn fun i => A (t i)).prod

/-- The average of the matrices. -/
noncomputable def avgAll (n d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((n : ℝ)⁻¹) • ∑ i, A i

/-- The Recht–Ré inequality for products of length six, for all `n`-tuples of complex Hermitian
positive semidefinite `d × d` matrices. -/
def RechtRe6Holds (n d : ℕ) : Prop :=
  ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ, (∀ i, (A i).PosSemidef) →
    ‖avgDistinct6 n d A‖ ≤ ‖avgAll n d A‖ ^ 6

/-- The lower bound `-‖avgAll n d A‖ ^ 6 ≤ avgDistinct6 n d A` in the order of Hermitian
matrices. -/
def RechtRe6LowerHolds (n d : ℕ) : Prop :=
  ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ, (∀ i, (A i).PosSemidef) →
    (‖avgAll n d A‖ ^ 6 • (1 : Matrix (Fin d) (Fin d) ℂ) + avgDistinct6 n d A).PosSemidef

/-- The upper bound `avgDistinct6 n d A ≤ ‖avgAll n d A‖ ^ 6` in the order of Hermitian
matrices. -/
def RechtRe6UpperHolds (n d : ℕ) : Prop :=
  ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ, (∀ i, (A i).PosSemidef) →
    (‖avgAll n d A‖ ^ 6 • (1 : Matrix (Fin d) (Fin d) ℂ) - avgDistinct6 n d A).PosSemidef

/-- The exact thresholds for products of length six. -/
def TargetProp : Prop :=
  (∀ n d : ℕ, 8 ≤ n → 1 ≤ d → RechtRe6Holds n d ∧ RechtRe6LowerHolds n d) ∧
    (∀ n d : ℕ, 7 ≤ n → 1 ≤ d → RechtRe6UpperHolds n d) ∧
    (∀ d : ℕ, 2 ≤ d → ¬ RechtRe6Holds 6 d ∧ ¬ RechtRe6LowerHolds 6 d) ∧
    (∀ d : ℕ, 3 ≤ d → ¬ RechtRe6UpperHolds 6 d) ∧
    ∀ d : ℕ, 7 ≤ d → ¬ RechtRe6Holds 7 d ∧ ¬ RechtRe6LowerHolds 7 d

/-- `TargetProp` in the form of three equivalences, for `n ≥ 6` and `d ≥ 7`. `TargetProp` is a
hypothesis here; it is not proved in this file. -/
theorem holds_iff_of_targetProp (h : TargetProp) (n d : ℕ) (hn : 6 ≤ n) (hd : 7 ≤ d) :
    (RechtRe6Holds n d ↔ 8 ≤ n) ∧ (RechtRe6LowerHolds n d ↔ 8 ≤ n) ∧
      (RechtRe6UpperHolds n d ↔ 7 ≤ n) := by
  obtain ⟨h8, h7, l6, u6, l7⟩ := h
  have hd1 : 1 ≤ d := by omega
  have key : ¬ 8 ≤ n → ¬ RechtRe6Holds n d ∧ ¬ RechtRe6LowerHolds n d := by
    intro hn8
    obtain rfl | rfl : n = 6 ∨ n = 7 := by omega
    · exact l6 d (by omega)
    · exact l7 d hd
  refine ⟨⟨fun H => ?_, fun h => (h8 n d h hd1).1⟩, ⟨fun H => ?_, fun h => (h8 n d h hd1).2⟩,
    ⟨fun H => ?_, fun h => h7 n d h hd1⟩⟩
  · exact by_contra fun h => (key h).1 H
  · exact by_contra fun h => (key h).2 H
  · by_contra h
    obtain rfl : n = 6 := by omega
    exact u6 d (by omega) H

/-- The norm used in this file is the operator norm of the matrix acting on Euclidean space. -/
theorem norm_eq_opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M‖ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ :=
  Matrix.l2_opNorm_def M

/-- The normalizing factor in `avgDistinct6` is the number of terms of the sum. -/
theorem card_injective (n k : ℕ) :
    (Finset.univ.filter fun t : Fin k → Fin n => Function.Injective t).card =
      n.descFactorial k := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- The product of length six, written out. -/
theorem prod_six {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (t : Fin 6 → Fin n) :
    (List.ofFn fun i => A (t i)).prod =
      A (t 0) * A (t 1) * A (t 2) * A (t 3) * A (t 4) * A (t 5) := by
  simp [List.ofFn_succ, Matrix.mul_assoc]

/-- The rank-one matrices `v * vᴴ` with `v = (1, i)`, for `i = 0, 1, …, 7`. -/
def witness (i : Fin 8) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec ![1, ((i : ℕ) : ℂ)] (star ![1, ((i : ℕ) : ℂ)])

/-- The hypotheses of the positive part of `TargetProp` are satisfied, with `n = 8` and `d = 2`, by
eight positive semidefinite matrices no two of which commute, and there are sextuples of pairwise
distinct indices. -/
theorem hypotheses_nonvacuous :
    (∃ A : Fin 8 → Matrix (Fin 2) (Fin 2) ℂ,
      8 ≤ 8 ∧ 1 ≤ 2 ∧ (∀ i, (A i).PosSemidef) ∧ ∀ i j, i ≠ j → A i * A j ≠ A j * A i) ∧
      ∃ t : Fin 6 → Fin 8, Function.Injective t := by
  have key : ∀ i j, i ≠ j → witness i * witness j ≠ witness j * witness i := by
    intro i j hij h
    have entry : ∀ (k : Fin 8) (a b : Fin 2),
        witness k a b = ![1, ((k : ℕ) : ℂ)] a * star (![1, ((k : ℕ) : ℂ)] b) := fun _ _ _ => rfl
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, entry, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_one, star_natCast, one_mul] at h01
    norm_cast at h01
    have h' : (1 + (i : ℕ) * j) * j = (1 + (i : ℕ) * j) * i := by linarith
    exact hij (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) h').symm)
  exact ⟨⟨witness, le_rfl, one_le_two, fun i => Matrix.posSemidef_vecMulVec_self_star _, key⟩,
    Fin.castLE (by norm_num), Fin.castLE_injective _⟩

end AutoMath.RechtRe6
