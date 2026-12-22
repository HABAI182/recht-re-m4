module

public import Mathlib.Analysis.CStarAlgebra.Matrix

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The upper Recht–Ré bound for products of length five of five matrices

The first of the two inequalities in the conjecture "Operator Inequality of Noncommutative
Arithmetic and Geometric Means" of B. Recht and C. Ré, arXiv:1202.4184, for products of length
`k = 5` bounds the norm of the average `W` of `A i₁ * A i₂ * A i₃ * A i₄ * A i₅` over pairwise
distinct indices by `r = ‖P‖ ^ 5`, where `P` is the average of the `A i`. As `P` is positive
semidefinite, `r` is also the norm of `P ^ 5`.

The matrix `W` is Hermitian, so the inequality consists of a lower bound `-r ≤ W` and an upper bound
`W ≤ r`. The target is the upper bound for `n = 5` matrices, the smallest number for which there are
five distinct indices, in every dimension `d ≥ 1`.

Nothing is claimed here about the lower bound or about other values of `n`.

The norm `‖·‖` on `Matrix (Fin d) (Fin d) ℂ` is the operator norm induced by the Euclidean norm
on `ℂ ^ d`. It is Mathlib's scoped instance `Matrix.Norms.L2Operator`; see `norm_eq_opNorm`.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.RechtRe5Upper

/-- The average of `A t(0) * A t(1) * A t(2) * A t(3) * A t(4)` over all quintuples `t` of pairwise
distinct indices. It is meant for `n ≥ 5`, where the number `n (n - 1) ⋯ (n - 4)` of such quintuples
is nonzero. -/
noncomputable def avgDistinct5 (n d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((n.descFactorial 5 : ℝ)⁻¹) •
    ∑ t : Fin 5 → Fin n with Function.Injective t, (List.ofFn fun i => A (t i)).prod

/-- The average of the matrices. -/
noncomputable def avgAll (n d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((n : ℝ)⁻¹) • ∑ i, A i

/-- The upper bound `avgDistinct5 n d A ≤ ‖avgAll n d A‖ ^ 5` in the order of Hermitian matrices,
for all `n`-tuples of complex Hermitian positive semidefinite `d × d` matrices. -/
def RechtRe5UpperHolds (n d : ℕ) : Prop :=
  ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ, (∀ i, (A i).PosSemidef) →
    (‖avgAll n d A‖ ^ 5 • (1 : Matrix (Fin d) (Fin d) ℂ) - avgDistinct5 n d A).PosSemidef

/-- The upper bound for products of length five holds for five matrices in every dimension. -/
def TargetProp : Prop :=
  ∀ d : ℕ, 1 ≤ d → RechtRe5UpperHolds 5 d

/-- The norm used in this file is the operator norm of the matrix acting on Euclidean space. -/
theorem norm_eq_opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M‖ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ :=
  Matrix.l2_opNorm_def M

/-- The normalizing factor in `avgDistinct5` is the number of terms of the sum. -/
theorem card_injective (n k : ℕ) :
    (Finset.univ.filter fun t : Fin k → Fin n => Function.Injective t).card =
      n.descFactorial k := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- The product of length five, written out. -/
theorem prod_five {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) (t : Fin 5 → Fin n) :
    (List.ofFn fun i => A (t i)).prod = A (t 0) * A (t 1) * A (t 2) * A (t 3) * A (t 4) := by
  simp [List.ofFn_succ, Matrix.mul_assoc]

/-- The rank-one matrices `v * vᴴ` with `v = (1, i)`, for `i = 0, 1, …, 4`. -/
def witness (i : Fin 5) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec ![1, ((i : ℕ) : ℂ)] (star ![1, ((i : ℕ) : ℂ)])

/-- The hypotheses of `TargetProp` are satisfied, with `d = 2`, by five positive semidefinite
matrices no two of which commute, and there are quintuples of pairwise distinct indices. -/
theorem hypotheses_nonvacuous :
    (∃ A : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ,
      1 ≤ 2 ∧ (∀ i, (A i).PosSemidef) ∧ ∀ i j, i ≠ j → A i * A j ≠ A j * A i) ∧
      ∃ t : Fin 5 → Fin 5, Function.Injective t := by
  have key : ∀ i j, i ≠ j → witness i * witness j ≠ witness j * witness i := by
    intro i j hij h
    have entry : ∀ (k : Fin 5) (a b : Fin 2),
        witness k a b = ![1, ((k : ℕ) : ℂ)] a * star (![1, ((k : ℕ) : ℂ)] b) := fun _ _ _ => rfl
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, entry, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_one, star_natCast, one_mul] at h01
    norm_cast at h01
    have h' : (1 + (i : ℕ) * j) * j = (1 + (i : ℕ) * j) * i := by linarith
    exact hij (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) h').symm)
  exact ⟨⟨witness, one_le_two, fun i => Matrix.posSemidef_vecMulVec_self_star _, key⟩,
    id, Function.injective_id⟩

end AutoMath.RechtRe5Upper
