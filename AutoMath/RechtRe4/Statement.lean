module

public import Mathlib.Analysis.CStarAlgebra.Matrix

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The Recht–Ré noncommutative arithmetic–geometric mean inequality, products of length four

This is the first of the two inequalities in the conjecture "Operator Inequality of Noncommutative
Arithmetic and Geometric Means" of B. Recht and C. Ré, arXiv:1202.4184, for products of length
`k = 4`: the norm of the average of `A i₁ * A i₂ * A i₃ * A i₄` over pairwise distinct indices is
at most the norm of the fourth power of the average of the `A i`.

The norm `‖·‖` on `Matrix (Fin d) (Fin d) ℂ` is the operator norm induced by the Euclidean norm
on `ℂ ^ d`. It is Mathlib's scoped instance `Matrix.Norms.L2Operator`; see `norm_eq_opNorm`.

The second inequality of the same conjecture, on the products
`A i₄ * A i₃ * A i₂ * A i₁ * A i₁ * A i₂ * A i₃ * A i₄`, is not part of this statement.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.RechtRe4

/-- The sum of `A i₁ * A i₂ * A i₃ * A i₄` over all ordered quadruples of pairwise distinct
indices, that is, over all injective maps `Fin 4 → Fin n`. -/
noncomputable def distinctSum {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ f : Fin 4 ↪ Fin n, A (f 0) * A (f 1) * A (f 2) * A (f 3)

/-- The Recht–Ré inequality for products of length four: all `n ≥ 4`, all dimensions `d ≥ 1`,
and all `n`-tuples of complex Hermitian positive semidefinite `d × d` matrices. The scalars are
real numbers, so no truncated subtraction or integer division occurs. -/
def TargetProp : Prop :=
  ∀ n d : ℕ, 4 ≤ n → 1 ≤ d →
    ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ, (∀ i, (A i).PosSemidef) →
      ‖((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))⁻¹ • distinctSum A‖ ≤
        ‖((n : ℝ)⁻¹ • ∑ i, A i) ^ 4‖

/-- The norm used in `TargetProp` is the operator norm of the matrix acting on Euclidean space. -/
theorem norm_eq_opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M‖ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ :=
  Matrix.l2_opNorm_def M

/-- The normalizing factor in `TargetProp` is the number of terms of `distinctSum`. -/
theorem card_quadruples {n : ℕ} (hn : 4 ≤ n) :
    (Fintype.card (Fin 4 ↪ Fin n) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  simp only [Nat.descFactorial, Nat.reduceSubDiff]
  push_cast
  ring

/-- The rank-one matrices `v * vᴴ` with `v = (1, i)`, for `i = 0, 1, 2, 3`. -/
def witness (i : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec ![1, ((i : ℕ) : ℂ)] (star ![1, ((i : ℕ) : ℂ)])

/-- The hypotheses of `TargetProp` are satisfied, with `n = 4` and `d = 2`, by four positive
semidefinite matrices no two of which commute. -/
theorem hypotheses_nonvacuous :
    ∃ A : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ,
      4 ≤ 4 ∧ 1 ≤ 2 ∧ (∀ i, (A i).PosSemidef) ∧ A 0 * A 1 ≠ A 1 * A 0 ∧
        ∀ i j, i ≠ j → A i * A j ≠ A j * A i := by
  have key : ∀ i j, i ≠ j → witness i * witness j ≠ witness j * witness i := by
    intro i j hij h
    have entry : ∀ (k : Fin 4) (a b : Fin 2),
        witness k a b = ![1, ((k : ℕ) : ℂ)] a * star (![1, ((k : ℕ) : ℂ)] b) := fun _ _ _ => rfl
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, entry, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_one, star_natCast, one_mul] at h01
    norm_cast at h01
    have h' : (1 + (i : ℕ) * j) * j = (1 + (i : ℕ) * j) * i := by linarith
    exact hij (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) h').symm)
  exact ⟨witness, le_rfl, one_le_two, fun i => Matrix.posSemidef_vecMulVec_self_star _,
    key 0 1 (by decide), key⟩

end AutoMath.RechtRe4
