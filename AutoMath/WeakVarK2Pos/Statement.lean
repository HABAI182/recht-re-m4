module

public import AutoMath.WeakVarK2.Statement

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The second Recht–Ré inequality for products of length two holds exactly for at most 38 matrices

The second of the two inequalities in the conjecture "Operator Inequality of Noncommutative
Arithmetic and Geometric Means" of B. Recht and C. Ré, arXiv:1202.4184, compares the averages of
`A i_k * ⋯ * A i₂ * A i₁ * A i₁ * A i₂ * ⋯ * A i_k` over index tuples drawn without and with
replacement from `n` positive semidefinite matrices. It claims that the norm of the average without
replacement is at most the norm of the average with replacement. `WeakVarHolds n k d` is this
inequality for all `n`-tuples of real symmetric positive semidefinite `d × d` matrices.

For `k = 2` the target consists of two parts. The inequality holds for `2 ≤ n ≤ 38` and every
dimension `d ≥ 1`. For `n ≥ 2` and every dimension `d ≥ 1 + n (n - 1)` it holds if and only if
`n ≤ 38`. Nothing is claimed for `n ≥ 39` and smaller dimensions.
-/

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.WeakVarK2 (WeakVarHolds)

/-- For `k = 2` the inequality holds for `2 ≤ n ≤ 38` in every dimension, and in the dimensions
`d ≥ 1 + n (n - 1)` it holds only for these `n`. -/
def TargetProp : Prop :=
  (∀ n d : ℕ, 2 ≤ n → n ≤ 38 → 1 ≤ d → WeakVarHolds n 2 d) ∧
    (∀ n d : ℕ, 2 ≤ n → 1 + n * (n - 1) ≤ d → (WeakVarHolds n 2 d ↔ n ≤ 38))

/-- In every dimension `d ≥ 2` there are `n` positive semidefinite matrices no two of which
commute. -/
theorem exists_noncommuting (n d : ℕ) (hd : 2 ≤ d) :
    ∃ A : Fin n → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (A i).PosSemidef) ∧ ∀ i j, i ≠ j → A i * A j ≠ A j * A i := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have dot : ∀ i j : ℕ, star (WeakVarK2.witnessVec (e + 2) i) ⬝ᵥ WeakVarK2.witnessVec (e + 2) j =
      1 + (i : ℝ) * j := by
    intro i j
    simp [dotProduct, Fin.sum_univ_succ, WeakVarK2.witnessVec]
  have key : ∀ i j : ℕ, ∀ a b : Fin (e + 2),
      (Matrix.vecMulVec (WeakVarK2.witnessVec (e + 2) i) (star (WeakVarK2.witnessVec (e + 2) i)) *
        Matrix.vecMulVec (WeakVarK2.witnessVec (e + 2) j)
          (star (WeakVarK2.witnessVec (e + 2) j))) a b =
      WeakVarK2.witnessVec (e + 2) i a * (1 + i * j) * WeakVarK2.witnessVec (e + 2) j b := by
    intro i j a b
    rw [Matrix.vecMulVec_mul_vecMulVec, dot, Matrix.vecMulVec_apply]
    simp only [Pi.smul_apply, star_trivial, smul_eq_mul]
    ring
  refine ⟨fun i => Matrix.vecMulVec (WeakVarK2.witnessVec (e + 2) i)
    (star (WeakVarK2.witnessVec (e + 2) i)),
    fun i => Matrix.posSemidef_vecMulVec_self_star _, fun i j hij h => ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  rw [key, key] at h01
  simp only [WeakVarK2.witnessVec, Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false,
    one_mul] at h01
  norm_cast at h01
  have h' : (1 + (i : ℕ) * j) * j = (1 + (i : ℕ) * j) * i := by linarith
  exact hij (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) h').symm)

/-- The hypotheses of `WeakVarHolds n 2 d` are satisfied in the whole range of the target. In the
first part there are `n` nonzero positive semidefinite matrices, and for `d ≥ 2` they can be chosen
such that no two of them commute. In the second part there are always `n` positive semidefinite
matrices no two of which commute. In both parts there are pairs of distinct indices. -/
theorem hypotheses_nonvacuous :
    (∀ n d : ℕ, 2 ≤ n → n ≤ 38 → 1 ≤ d →
      (∃ A : Fin n → Matrix (Fin d) (Fin d) ℝ, (∀ i, (A i).PosSemidef) ∧ ∀ i, A i ≠ 0) ∧
      (2 ≤ d → ∃ A : Fin n → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (A i).PosSemidef) ∧ ∀ i j, i ≠ j → A i * A j ≠ A j * A i) ∧
        ∃ t : Fin 2 → Fin n, Function.Injective t) ∧
    (∀ n d : ℕ, 2 ≤ n → 1 + n * (n - 1) ≤ d →
      (∃ A : Fin n → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (A i).PosSemidef) ∧ ∀ i j, i ≠ j → A i * A j ≠ A j * A i) ∧
        ∃ t : Fin 2 → Fin n, Function.Injective t) := by
  refine ⟨fun n d hn _ hd => ⟨⟨fun _ => 1, fun _ => Matrix.PosSemidef.one, fun _ h => ?_⟩,
    exists_noncommuting n d, Fin.castLE hn, Fin.castLE_injective _⟩, fun n d hn hd =>
    ⟨exists_noncommuting n d ?_, Fin.castLE hn, Fin.castLE_injective _⟩⟩
  · have h1 := congrFun (congrFun h ⟨0, hd⟩) ⟨0, hd⟩
    simp at h1
  · have h1 : 2 * 1 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
    omega

end AutoMath.WeakVarK2Pos
