module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Order.Star.Real

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The second Recht–Ré inequality fails for seven matrices and products of length seven

The second of the two inequalities in the conjecture "Operator Inequality of Noncommutative
Arithmetic and Geometric Means" of B. Recht and C. Ré, arXiv:1202.4184, compares the averages of
`A i_k * ⋯ * A i₂ * A i₁ * A i₁ * A i₂ * ⋯ * A i_k` over index tuples drawn without and with
replacement from `n` positive semidefinite matrices. It claims that the norm of the average without
replacement is at most the norm of the average with replacement.

The target is the failure of this inequality for `k = n = 7` in every dimension `d ≥ 7`. The
matrices here are real symmetric. The first inequality of the conjecture, on the products
`A i₁ * ⋯ * A i_k`, is not part of this statement, and nothing is claimed for `d < 7`.

The norm `‖·‖` on `Matrix (Fin d) (Fin d) ℝ` is the operator norm induced by the Euclidean norm
on `ℝ ^ d`. It is Mathlib's scoped instance `Matrix.Norms.L2Operator`; see `norm_eq_opNorm`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace AutoMath.WeakVar77

/-- The product `A t(k-1) * ⋯ * A t(1) * A t(0) * A t(0) * A t(1) * ⋯ * A t(k-1)`. -/
noncomputable def wordProd {n k d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (t : Fin k → Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  (List.ofFn fun i => A (t i)).reverse.prod * (List.ofFn fun i => A (t i)).prod

/-- The average of `wordProd A t` over all `k`-tuples `t` of pairwise distinct indices. It is meant
for `k ≤ n`, where the number `n (n - 1) ⋯ (n - k + 1)` of such tuples is nonzero. -/
noncomputable def E_wo (n k d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((n.descFactorial k : ℝ)⁻¹) • ∑ t : Fin k → Fin n with Function.Injective t, wordProd A t

/-- The average of `wordProd A t` over all `n ^ k` tuples `t`. -/
noncomputable def E_wr (n k d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (((n : ℝ) ^ k)⁻¹) • ∑ t : Fin k → Fin n, wordProd A t

/-- The second Recht–Ré inequality for products of length `k`, for all `n`-tuples of real symmetric
positive semidefinite `d × d` matrices. -/
def WeakVarHolds (n k d : ℕ) : Prop :=
  ∀ A : Fin n → Matrix (Fin d) (Fin d) ℝ, (∀ i, (A i).PosSemidef) →
    ‖E_wo n k d A‖ ≤ ‖E_wr n k d A‖

/-- The inequality fails for `k = n = 7` in every dimension `d ≥ 7`. -/
def TargetProp : Prop :=
  ∀ d : ℕ, 7 ≤ d → ¬ WeakVarHolds 7 7 d

/-- The norm used in `WeakVarHolds` is the operator norm of the matrix acting on Euclidean
space. -/
theorem norm_eq_opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖M‖ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ :=
  Matrix.l2_opNorm_def M

/-- The normalizing factor in `E_wo` is the number of terms of the sum. -/
theorem card_injective (n k : ℕ) :
    (Finset.univ.filter fun t : Fin k → Fin n => Function.Injective t).card =
      n.descFactorial k := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- The word of length three, written out. -/
theorem wordProd_three {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : Fin 3 → Fin n) :
    wordProd A t = A (t 2) * A (t 1) * A (t 0) * A (t 0) * A (t 1) * A (t 2) := by
  simp [wordProd, List.ofFn_succ, Matrix.mul_assoc]

/-- The rank-one matrices `v * vᵀ` with `v = (1, i, 0, 0, 0, 0, 0)`, for `i = 0, 1, …, 6`. -/
def witness (i : Fin 7) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.vecMulVec ![1, ((i : ℕ) : ℝ), 0, 0, 0, 0, 0] (star ![1, ((i : ℕ) : ℝ), 0, 0, 0, 0, 0])

/-- The hypotheses of `WeakVarHolds 7 7 7` are satisfied by seven positive semidefinite matrices no
two of which commute, and there are tuples of seven pairwise distinct indices. -/
theorem hypotheses_nonvacuous :
    (∃ A : Fin 7 → Matrix (Fin 7) (Fin 7) ℝ,
      (∀ i, (A i).PosSemidef) ∧ ∀ i j, i ≠ j → A i * A j ≠ A j * A i) ∧
      ∃ t : Fin 7 → Fin 7, Function.Injective t := by
  have key : ∀ i j a b : Fin 7, (witness i * witness j) a b =
      ![1, ((i : ℕ) : ℝ), 0, 0, 0, 0, 0] a * (1 + (i : ℕ) * (j : ℕ)) *
        ![1, ((j : ℕ) : ℝ), 0, 0, 0, 0, 0] b := by
    intro i j a b
    rw [witness, witness, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_apply]
    simp [dotProduct, Fin.sum_univ_succ]
    ring
  refine ⟨⟨witness, fun i => Matrix.posSemidef_vecMulVec_self_star _, fun i j hij h => ?_⟩,
    id, Function.injective_id⟩
  have h01 := congrFun (congrFun h 0) 1
  rw [key, key] at h01
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h01
  norm_cast at h01
  have h' : (1 + (i : ℕ) * j) * j = (1 + (i : ℕ) * j) * i := by linarith
  exact hij (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) h').symm)

end AutoMath.WeakVar77
