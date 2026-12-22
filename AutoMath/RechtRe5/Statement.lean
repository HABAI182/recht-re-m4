module

public import Mathlib.Analysis.CStarAlgebra.Matrix

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The Recht–Ré noncommutative arithmetic–geometric mean inequality, products of length five

This is the first of the two inequalities in the conjecture "Operator Inequality of Noncommutative
Arithmetic and Geometric Means" of B. Recht and C. Ré, arXiv:1202.4184, for products of length
`k = 5`: the norm of the average of `A i₁ * A i₂ * A i₃ * A i₄ * A i₅` over pairwise distinct
indices is at most the norm of the fifth power of the average of the `A i`.

The target is the exact range of `n`: the inequality holds for every `n ≥ 6` in every dimension
`d ≥ 1`, and it fails for `n = 5` in every dimension `d ≥ 2`. Dimension `d = 1` is left out of the
negative part because there the matrices are nonnegative real numbers and the inequality is the
scalar one. For `n < 5` there are no five distinct indices and the average is not defined.

The norm `‖·‖` on `Matrix (Fin d) (Fin d) ℂ` is the operator norm induced by the Euclidean norm
on `ℂ ^ d`. It is Mathlib's scoped instance `Matrix.Norms.L2Operator`; see `norm_eq_opNorm`.

The second inequality of the same conjecture, on the products
`A i₅ * A i₄ * A i₃ * A i₂ * A i₁ * A i₁ * A i₂ * A i₃ * A i₄ * A i₅`, is not part of this
statement.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.RechtRe5

/-- The sum of `A i₁ * A i₂ * A i₃ * A i₄ * A i₅` over all ordered quintuples of pairwise distinct
indices, that is, over all injective maps `Fin 5 → Fin n`. -/
noncomputable def distinctSum5 {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ f : Fin 5 ↪ Fin n, A (f 0) * A (f 1) * A (f 2) * A (f 3) * A (f 4)

/-- The Recht–Ré inequality for products of length five, for all `n`-tuples of complex Hermitian
positive semidefinite `d × d` matrices. The scalars are real numbers, so no truncated subtraction
or integer division occurs. It is meant for `n ≥ 5`, where the normalizing factor is nonzero. -/
def RechtRe5Holds (n d : ℕ) : Prop :=
  ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ, (∀ i, (A i).PosSemidef) →
    ‖((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4))⁻¹ •
        distinctSum5 A‖ ≤
      ‖((n : ℝ)⁻¹ • ∑ i, A i) ^ 5‖

/-- The exact threshold for products of length five: the inequality holds for all `n ≥ 6` and all
dimensions `d ≥ 1`, and it fails for `n = 5` in every dimension `d ≥ 2`. -/
def TargetProp : Prop :=
  (∀ n d : ℕ, 6 ≤ n → 1 ≤ d → RechtRe5Holds n d) ∧
    ∀ d : ℕ, 2 ≤ d → ¬ RechtRe5Holds 5 d

/-- `TargetProp` in the form of an equivalence: for `n ≥ 5` and `d ≥ 2`, the inequality holds
exactly when `n ≥ 6`. `TargetProp` is a hypothesis here; it is not proved in this file. -/
theorem holds_iff_of_targetProp (h : TargetProp) :
    ∀ n d : ℕ, 5 ≤ n → 2 ≤ d → (RechtRe5Holds n d ↔ 6 ≤ n) := by
  intro n d hn hd
  refine ⟨fun H => ?_, fun h6 => h.1 n d h6 (one_le_two.trans hd)⟩
  rcases hn.eq_or_lt with rfl | h6
  · exact absurd H (h.2 d hd)
  · exact h6

/-- The norm used in `RechtRe5Holds` is the operator norm of the matrix acting on Euclidean
space. -/
theorem norm_eq_opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M‖ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ :=
  Matrix.l2_opNorm_def M

/-- The normalizing factor in `RechtRe5Holds` is the number of terms of `distinctSum5`. -/
theorem card_quintuples {n : ℕ} (hn : 5 ≤ n) :
    (Fintype.card (Fin 5 ↪ Fin n) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  simp only [Nat.descFactorial, Nat.reduceSubDiff]
  push_cast
  ring

/-- The rank-one matrices `v * vᴴ` with `v = (1, i)`, for `i = 0, 1, 2, 3, 4, 5`. -/
def witness (i : Fin 6) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec ![1, ((i : ℕ) : ℂ)] (star ![1, ((i : ℕ) : ℂ)])

/-- The hypotheses of the positive part of `TargetProp` are satisfied, with `n = 6` and `d = 2`, by
six positive semidefinite matrices no two of which commute. -/
theorem hypotheses_nonvacuous :
    ∃ A : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ,
      6 ≤ 6 ∧ 1 ≤ 2 ∧ (∀ i, (A i).PosSemidef) ∧ A 0 * A 1 ≠ A 1 * A 0 ∧
        ∀ i j, i ≠ j → A i * A j ≠ A j * A i := by
  have key : ∀ i j, i ≠ j → witness i * witness j ≠ witness j * witness i := by
    intro i j hij h
    have entry : ∀ (k : Fin 6) (a b : Fin 2),
        witness k a b = ![1, ((k : ℕ) : ℂ)] a * star (![1, ((k : ℕ) : ℂ)] b) := fun _ _ _ => rfl
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, entry, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_one, star_natCast, one_mul] at h01
    norm_cast at h01
    have h' : (1 + (i : ℕ) * j) * j = (1 + (i : ℕ) * j) * i := by linarith
    exact hij (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) h').symm)
  exact ⟨witness, le_rfl, one_le_two, fun i => Matrix.posSemidef_vecMulVec_self_star _,
    key 0 1 (by decide), key⟩

end AutoMath.RechtRe5
