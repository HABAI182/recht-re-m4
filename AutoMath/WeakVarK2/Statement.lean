module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Order.Star.Real

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The second Recht–Ré inequality fails for products of length two and at least 52 matrices

The second of the two inequalities in the conjecture "Operator Inequality of Noncommutative
Arithmetic and Geometric Means" of B. Recht and C. Ré, arXiv:1202.4184, compares the averages of
`A i_k * ⋯ * A i₂ * A i₁ * A i₁ * A i₂ * ⋯ * A i_k` over index tuples drawn without and with
replacement from `n` positive semidefinite matrices. It claims that the norm of the average without
replacement is at most the norm of the average with replacement.

The target is the failure of this inequality for `k = 2`, every `n ≥ 52` and every dimension
`d ≥ n - 1`. For `k = 2` the products are `A j * A i * A i * A j`. The matrices here are real
symmetric. The first inequality of the conjecture, on the products `A i₁ * ⋯ * A i_k`, is not part
of this statement, and nothing is claimed for `n < 52` or for `d < n - 1`.

The norm `‖·‖` on `Matrix (Fin d) (Fin d) ℝ` is the operator norm induced by the Euclidean norm
on `ℝ ^ d`. It is Mathlib's scoped instance `Matrix.Norms.L2Operator`; see `norm_eq_opNorm`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace AutoMath.WeakVarK2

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

/-- The inequality fails for `k = 2`, every `n ≥ 52` and every dimension `d ≥ n - 1`. -/
def TargetProp : Prop :=
  ∀ n d : ℕ, 52 ≤ n → n - 1 ≤ d → ¬ WeakVarHolds n 2 d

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

/-- The word of length two, written out. -/
theorem wordProd_two {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : Fin 2 → Fin n) :
    wordProd A t = A (t 1) * A (t 0) * A (t 0) * A (t 1) := by
  simp [wordProd, List.ofFn_succ, Matrix.mul_assoc]

/-- The vector `(1, i, 0, …, 0)`. -/
def witnessVec (d i : ℕ) (a : Fin d) : ℝ :=
  if (a : ℕ) = 0 then 1 else if (a : ℕ) = 1 then (i : ℝ) else 0

/-- For all `n` and `d` in the range of the target, the hypotheses of `WeakVarHolds n 2 d` are
satisfied by `n` positive semidefinite matrices no two of which commute, and there are pairs of
distinct indices. -/
theorem hypotheses_nonvacuous :
    ∀ n d : ℕ, 52 ≤ n → n - 1 ≤ d →
      (∃ A : Fin n → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (A i).PosSemidef) ∧ ∀ i j, i ≠ j → A i * A j ≠ A j * A i) ∧
        ∃ t : Fin 2 → Fin n, Function.Injective t := by
  intro n d hn hd
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have dot : ∀ i j : ℕ,
      star (witnessVec (e + 2) i) ⬝ᵥ witnessVec (e + 2) j = 1 + (i : ℝ) * j := by
    intro i j
    simp [dotProduct, Fin.sum_univ_succ, witnessVec]
  have key : ∀ i j : ℕ, ∀ a b : Fin (e + 2),
      (Matrix.vecMulVec (witnessVec (e + 2) i) (star (witnessVec (e + 2) i)) *
        Matrix.vecMulVec (witnessVec (e + 2) j) (star (witnessVec (e + 2) j))) a b =
      witnessVec (e + 2) i a * (1 + i * j) * witnessVec (e + 2) j b := by
    intro i j a b
    rw [Matrix.vecMulVec_mul_vecMulVec, dot, Matrix.vecMulVec_apply]
    simp only [Pi.smul_apply, star_trivial, smul_eq_mul]
    ring
  refine ⟨⟨fun i => Matrix.vecMulVec (witnessVec (e + 2) i) (star (witnessVec (e + 2) i)),
    fun i => Matrix.posSemidef_vecMulVec_self_star _, fun i j hij h => ?_⟩,
    Fin.castLE (by omega), Fin.castLE_injective _⟩
  have h01 := congrFun (congrFun h 0) 1
  rw [key, key] at h01
  simp only [witnessVec, Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false,
    one_mul] at h01
  norm_cast at h01
  have h' : (1 + (i : ℕ) * j) * j = (1 + (i : ℕ) * j) * i := by linarith
  exact hij (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) h').symm)

end AutoMath.WeakVarK2
