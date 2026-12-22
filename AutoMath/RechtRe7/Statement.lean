module

public import Mathlib.Analysis.CStarAlgebra.Matrix

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The Recht–Ré noncommutative arithmetic–geometric mean inequality, products of length seven

This is the first of the two inequalities in the conjecture "Operator Inequality of Noncommutative
Arithmetic and Geometric Means" of B. Recht and C. Ré, arXiv:1202.4184, for products of length
`k = 7`: the norm of the average `W` of `A i₁ * A i₂ * ⋯ * A i₇` over pairwise distinct indices is
at most `r = ‖P‖ ^ 7`, where `P` is the average of the `A i`. As `P` is positive semidefinite, `r`
is also the norm of `P ^ 7`.

The matrix `W` is Hermitian, so the inequality consists of a lower bound `-r ≤ W` and an upper bound
`W ≤ r`. The target is the exact range of `n` for the inequality and for both bounds:

* the inequality and the lower bound hold for all `n ≥ 11`;
* the upper bound holds for all `n ≥ 9`;
* the inequality fails for `n = 7` in every dimension `d ≥ 3`, and for `n = 8, 9, 10` in every
  dimension `d ≥ n`;
* the lower bound fails for `n = 7, 8, 9, 10` in every dimension `d ≥ n`;
* the upper bound fails for `n = 7` in every dimension `d ≥ 3` and for `n = 8` in every dimension
  `d ≥ 9`.

Nothing is claimed for `n = 7, 8, 9, 10` in the smaller dimensions. For `n < 7` there are no seven
distinct indices; then the sum is empty and `W = 0`.

The norm `‖·‖` on `Matrix (Fin d) (Fin d) ℂ` is the operator norm induced by the Euclidean norm
on `ℂ ^ d`. It is Mathlib's scoped instance `Matrix.Norms.L2Operator`; see `norm_eq_opNorm`.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.RechtRe7

/-- The average of `A t(0) * A t(1) * ⋯ * A t(6)` over all septuples `t` of pairwise distinct
indices. It is meant for `n ≥ 7`, where the number `n (n - 1) ⋯ (n - 6)` of such septuples is
nonzero. -/
noncomputable def avgDistinct7 (n d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((n.descFactorial 7 : ℝ)⁻¹) •
    ∑ t : Fin 7 → Fin n with Function.Injective t, (List.ofFn fun i => A (t i)).prod

/-- The average of the matrices. -/
noncomputable def avgAll (n d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((n : ℝ)⁻¹) • ∑ i, A i

/-- The Recht–Ré inequality for products of length seven, for all `n`-tuples of complex Hermitian
positive semidefinite `d × d` matrices. -/
def RechtRe7Holds (n d : ℕ) : Prop :=
  ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ, (∀ i, (A i).PosSemidef) →
    ‖avgDistinct7 n d A‖ ≤ ‖avgAll n d A‖ ^ 7

/-- The lower bound `-‖avgAll n d A‖ ^ 7 ≤ avgDistinct7 n d A` in the order of Hermitian
matrices. -/
def RechtRe7LowerHolds (n d : ℕ) : Prop :=
  ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ, (∀ i, (A i).PosSemidef) →
    (‖avgAll n d A‖ ^ 7 • (1 : Matrix (Fin d) (Fin d) ℂ) + avgDistinct7 n d A).PosSemidef

/-- The upper bound `avgDistinct7 n d A ≤ ‖avgAll n d A‖ ^ 7` in the order of Hermitian
matrices. -/
def RechtRe7UpperHolds (n d : ℕ) : Prop :=
  ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ, (∀ i, (A i).PosSemidef) →
    (‖avgAll n d A‖ ^ 7 • (1 : Matrix (Fin d) (Fin d) ℂ) - avgDistinct7 n d A).PosSemidef

/-- The exact thresholds for products of length seven. -/
def TargetProp : Prop :=
  (∀ n d : ℕ, 11 ≤ n → 1 ≤ d → RechtRe7Holds n d ∧ RechtRe7LowerHolds n d) ∧
    (∀ n d : ℕ, 9 ≤ n → 1 ≤ d → RechtRe7UpperHolds n d) ∧
    (∀ d : ℕ, 3 ≤ d → ¬ RechtRe7Holds 7 d ∧ ¬ RechtRe7UpperHolds 7 d) ∧
    (∀ d : ℕ, 7 ≤ d → ¬ RechtRe7LowerHolds 7 d) ∧
    (∀ d : ℕ, 8 ≤ d → ¬ RechtRe7Holds 8 d ∧ ¬ RechtRe7LowerHolds 8 d) ∧
    (∀ d : ℕ, 9 ≤ d → ¬ RechtRe7UpperHolds 8 d) ∧
    (∀ d : ℕ, 9 ≤ d → ¬ RechtRe7Holds 9 d ∧ ¬ RechtRe7LowerHolds 9 d) ∧
    ∀ d : ℕ, 10 ≤ d → ¬ RechtRe7Holds 10 d ∧ ¬ RechtRe7LowerHolds 10 d

/-- `TargetProp` in the form of three equivalences, for `n ≥ 7` and `d ≥ 10`. `TargetProp` is a
hypothesis here; it is not proved in this file. -/
theorem holds_iff_of_targetProp (h : TargetProp) (n d : ℕ) (hn : 7 ≤ n) (hd : 10 ≤ d) :
    (RechtRe7Holds n d ↔ 11 ≤ n) ∧ (RechtRe7LowerHolds n d ↔ 11 ≤ n) ∧
      (RechtRe7UpperHolds n d ↔ 9 ≤ n) := by
  obtain ⟨h11, h9, u7, l7, l8, u8, l9, l10⟩ := h
  have hd1 : 1 ≤ d := by omega
  have key : ¬ 11 ≤ n → ¬ RechtRe7Holds n d ∧ ¬ RechtRe7LowerHolds n d := by
    intro hn11
    obtain rfl | rfl | rfl | rfl : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    · exact ⟨(u7 d (by omega)).1, l7 d (by omega)⟩
    · exact l8 d (by omega)
    · exact l9 d (by omega)
    · exact l10 d hd
  refine ⟨⟨fun H => ?_, fun h => (h11 n d h hd1).1⟩, ⟨fun H => ?_, fun h => (h11 n d h hd1).2⟩,
    ⟨fun H => ?_, fun h => h9 n d h hd1⟩⟩
  · exact by_contra fun h => (key h).1 H
  · exact by_contra fun h => (key h).2 H
  · by_contra h
    obtain rfl | rfl : n = 7 ∨ n = 8 := by omega
    · exact (u7 d (by omega)).2 H
    · exact u8 d (by omega) H

/-- The norm used in this file is the operator norm of the matrix acting on Euclidean space. -/
theorem norm_eq_opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M‖ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ :=
  Matrix.l2_opNorm_def M

/-- The normalizing factor in `avgDistinct7` is the number of terms of the sum. -/
theorem card_injective (n k : ℕ) :
    (Finset.univ.filter fun t : Fin k → Fin n => Function.Injective t).card =
      n.descFactorial k := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- The product of length seven, written out. -/
theorem prod_seven {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (t : Fin 7 → Fin n) :
    (List.ofFn fun i => A (t i)).prod =
      A (t 0) * A (t 1) * A (t 2) * A (t 3) * A (t 4) * A (t 5) * A (t 6) := by
  simp [List.ofFn_succ, Matrix.mul_assoc]

/-- The rank-one matrices `v * vᴴ` with `v = (1, i)`, for `i = 0, 1, …, 10`. -/
def witness (i : Fin 11) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec ![1, ((i : ℕ) : ℂ)] (star ![1, ((i : ℕ) : ℂ)])

/-- The hypotheses of the positive part of `TargetProp` are satisfied, with `n = 11` and `d = 2`, by
eleven positive semidefinite matrices no two of which commute, and there are septuples of pairwise
distinct indices. -/
theorem hypotheses_nonvacuous :
    (∃ A : Fin 11 → Matrix (Fin 2) (Fin 2) ℂ,
      11 ≤ 11 ∧ 1 ≤ 2 ∧ (∀ i, (A i).PosSemidef) ∧ ∀ i j, i ≠ j → A i * A j ≠ A j * A i) ∧
      ∃ t : Fin 7 → Fin 11, Function.Injective t := by
  have key : ∀ i j, i ≠ j → witness i * witness j ≠ witness j * witness i := by
    intro i j hij h
    have entry : ∀ (k : Fin 11) (a b : Fin 2),
        witness k a b = ![1, ((k : ℕ) : ℂ)] a * star (![1, ((k : ℕ) : ℂ)] b) := fun _ _ _ => rfl
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, entry, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_one, star_natCast, one_mul] at h01
    norm_cast at h01
    have h' : (1 + (i : ℕ) * j) * j = (1 + (i : ℕ) * j) * i := by linarith
    exact hij (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) h').symm)
  exact ⟨⟨witness, le_rfl, one_le_two, fun i => Matrix.posSemidef_vecMulVec_self_star _, key⟩,
    Fin.castLE (by norm_num), Fin.castLE_injective _⟩

end AutoMath.RechtRe7
