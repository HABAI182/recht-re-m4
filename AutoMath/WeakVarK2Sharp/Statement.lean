module

public import AutoMath.WeakVarK2.Statement

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The second Recht–Ré inequality fails for products of length two and at least 39 matrices

The inequality is `AutoMath.WeakVarK2.WeakVarHolds n 2 d`: for all `n`-tuples of real symmetric
positive semidefinite `d × d` matrices, the operator norm of the average of `A j * A i * A i * A j`
over pairs of distinct indices is at most the norm of the average over all pairs. See
`AutoMath.WeakVarK2.Statement` for the definitions and for the source of the inequality.

The target is the failure of this inequality for every `n ≥ 39` and every `d ≥ 1 + n (n - 1)`.
Nothing is claimed here for `n < 39` or for smaller `d`.
-/

@[expose] public section

namespace AutoMath.WeakVarK2Sharp

open AutoMath.WeakVarK2 (WeakVarHolds)

/-- The inequality fails for `k = 2`, every `n ≥ 39` and every dimension `d ≥ 1 + n (n - 1)`. -/
def TargetProp : Prop :=
  ∀ n d : ℕ, 39 ≤ n → 1 + n * (n - 1) ≤ d → ¬ WeakVarHolds n 2 d

/-- For all `n` and `d` in the range of the target, the hypotheses of `WeakVarHolds n 2 d` are
satisfied by `n` positive semidefinite matrices no two of which commute, and there are pairs of
distinct indices. -/
theorem hypotheses_nonvacuous :
    ∀ n d : ℕ, 39 ≤ n → 1 + n * (n - 1) ≤ d →
      (∃ A : Fin n → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (A i).PosSemidef) ∧ ∀ i j, i ≠ j → A i * A j ≠ A j * A i) ∧
        ∃ t : Fin 2 → Fin n, Function.Injective t := by
  intro n d hn hd
  have h1 : n - 1 ≤ n * (n - 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : 39 * 38 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
  obtain ⟨⟨A, hA, hne⟩, -⟩ :=
    WeakVarK2.hypotheses_nonvacuous (max n 52) d (le_max_right _ _) (by omega)
  have hle : n ≤ max n 52 := le_max_left _ _
  exact ⟨⟨fun i => A (Fin.castLE hle i), fun i => hA _, fun i j hij =>
    hne _ _ ((Fin.castLE_injective hle).ne hij)⟩, Fin.castLE (by omega), Fin.castLE_injective _⟩

end AutoMath.WeakVarK2Sharp
