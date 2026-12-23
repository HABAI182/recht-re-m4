module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Pi.Bounds

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# A lower bound for the upper Recht–Ré threshold, for products of any length `m ≥ 7`

This is about the first of the two inequalities in the conjecture "Operator Inequality of
Noncommutative Arithmetic and Geometric Means" of B. Recht and C. Ré, arXiv:1202.4184, for products
of length `m`: the norm of the average `W` of `A i₁ * A i₂ * ⋯ * A iₘ` over pairwise distinct
indices is at most `r = ‖P‖ ^ m`, where `P` is the average of the `A i`. As `P` is positive
semidefinite, `r` is also the norm of `P ^ m`.

The matrix `W` is Hermitian, so the inequality consists of a lower bound `-r ≤ W` and an upper bound
`W ≤ r`. The target concerns the upper bound:

* it fails, and hence the inequality fails, whenever `m ≥ 7`, `m ≤ n < 3 / (1 - cos (2 π / m))` and
  `d ≥ n (n - 1) / 2`;
* so, if it holds for some `m ≥ 7`, `n ≥ m` and `d ≥ n (n - 1) / 2`, then
  `n ≥ 3 / (1 - cos (2 π / m)) > 3 m ^ 2 / (2 π ^ 2)`;
* so, if `N` is any number such that it holds for all `n ≥ N` with `n ≥ m` and all `d ≥ 1`, then
  `N ≥ ⌈3 / (1 - cos (2 π / m))⌉` and `N > 3 m ^ 2 / (2 π ^ 2)`.

For `2 ≤ m ≤ 6` there is no `n ≥ m` with `n < 3 / (1 - cos (2 π / m))`, so nothing is lost by the
condition `m ≥ 7`. Nothing is claimed for dimensions `d < n (n - 1) / 2`, or about the existence of
a number `N` as in the last item.

The norm `‖·‖` on `Matrix (Fin d) (Fin d) ℂ` is the operator norm induced by the Euclidean norm
on `ℂ ^ d`. It is Mathlib's scoped instance `Matrix.Norms.L2Operator`; see `norm_eq_opNorm`.
-/

@[expose] public section

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace AutoMath.UpperBoundFactor3

/-- The average of `A t(0) * A t(1) * ⋯ * A t(m - 1)` over all `m`-tuples `t` of pairwise distinct
indices. It is meant for `n ≥ m`, where the number `n (n - 1) ⋯ (n - m + 1)` of such tuples is
nonzero. -/
noncomputable def avgDistinct (m n d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((n.descFactorial m : ℝ)⁻¹) •
    ∑ t : Fin m → Fin n with Function.Injective t, (List.ofFn fun i => A (t i)).prod

/-- The average of the matrices. -/
noncomputable def avgAll (n d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((n : ℝ)⁻¹) • ∑ i, A i

/-- The Recht–Ré inequality for products of length `m`, for all `n`-tuples of complex Hermitian
positive semidefinite `d × d` matrices. -/
def RechtReHolds (m n d : ℕ) : Prop :=
  ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ, (∀ i, (A i).PosSemidef) →
    ‖avgDistinct m n d A‖ ≤ ‖avgAll n d A‖ ^ m

/-- The upper bound `avgDistinct m n d A ≤ ‖avgAll n d A‖ ^ m` in the order of Hermitian
matrices. -/
def RechtReUpperHolds (m n d : ℕ) : Prop :=
  ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ, (∀ i, (A i).PosSemidef) →
    (‖avgAll n d A‖ ^ m • (1 : Matrix (Fin d) (Fin d) ℂ) - avgDistinct m n d A).PosSemidef

/-- The upper bound, and with it the inequality, fails for `m ≤ n < 3 / (1 - cos (2 π / m))` in
every dimension `d ≥ n (n - 1) / 2`; and the two resulting lower bounds for `n` and for a
threshold `N`. -/
def TargetProp : Prop :=
  (∀ m n d : ℕ, 7 ≤ m → m ≤ n → (n : ℝ) * (1 - Real.cos (2 * Real.pi / m)) < 3 →
      n * (n - 1) / 2 ≤ d → ¬ RechtReUpperHolds m n d ∧ ¬ RechtReHolds m n d) ∧
    (∀ m n d : ℕ, 7 ≤ m → m ≤ n → n * (n - 1) / 2 ≤ d →
      RechtReUpperHolds m n d ∨ RechtReHolds m n d →
        3 / (1 - Real.cos (2 * Real.pi / m)) ≤ n ∧
          3 / (2 * Real.pi ^ 2) * (m : ℝ) ^ 2 < n) ∧
    ∀ m N : ℕ, 7 ≤ m → (∀ n d : ℕ, N ≤ n → m ≤ n → 1 ≤ d → RechtReUpperHolds m n d) →
      ⌈3 / (1 - Real.cos (2 * Real.pi / m))⌉₊ ≤ N ∧
        3 / (2 * Real.pi ^ 2) * (m : ℝ) ^ 2 < N

/-- The norm used in this file is the operator norm of the matrix acting on Euclidean space. -/
theorem norm_eq_opNorm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ‖M‖ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ :=
  Matrix.l2_opNorm_def M

/-- The normalizing factor in `avgDistinct` is the number of terms of the sum. -/
theorem card_injective (n k : ℕ) :
    (Finset.univ.filter fun t : Fin k → Fin n => Function.Injective t).card =
      n.descFactorial k := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

/-- For every `m ≥ 7` the hypotheses of the first part of `TargetProp` are satisfied by `n = m`,
so there is a failure for every length `m ≥ 7`. There are `m`-tuples of pairwise distinct indices,
and there are positive semidefinite matrices that are not all zero. -/
theorem hypotheses_nonvacuous :
    ∀ m : ℕ, 7 ≤ m → ∃ n d : ℕ, m ≤ n ∧ (n : ℝ) * (1 - Real.cos (2 * Real.pi / m)) < 3 ∧
      n * (n - 1) / 2 ≤ d ∧ (∃ t : Fin m → Fin n, Function.Injective t) ∧
        ∃ A : Fin n → Matrix (Fin d) (Fin d) ℂ, ∀ i, (A i).PosSemidef ∧ A i ≠ 0 := by
  intro m hm
  have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨m, m * (m - 1) / 2, le_rfl, ?_, le_rfl, ⟨id, Function.injective_id⟩,
    fun _ => 1, fun _ => ⟨Matrix.PosSemidef.one, ?_⟩⟩
  · have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi / m)
    have h2 : (m : ℝ) * ((2 * Real.pi / m) ^ 2 / 2) = 2 * Real.pi ^ 2 / m := by
      field_simp
    have h3 : 2 * Real.pi ^ 2 / m < 3 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    nlinarith
  · have h1 : 7 * 6 / 2 ≤ m * (m - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hm (by omega))
    have : Nonempty (Fin (m * (m - 1) / 2)) := ⟨⟨0, by omega⟩⟩
    exact one_ne_zero

end AutoMath.UpperBoundFactor3
