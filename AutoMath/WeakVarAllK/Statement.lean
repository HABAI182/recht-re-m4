module

public import AutoMath.WeakVarK2.Statement

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The second Recht–Ré inequality fails for every `k ≥ 61`, and for every `k ≥ 2` if `n` is large

The inequality is `AutoMath.WeakVarK2.WeakVarHolds n k d`: for all `n`-tuples of real symmetric
positive semidefinite `d × d` matrices, the operator norm of the average of
`A i_k * ⋯ * A i₁ * A i₁ * ⋯ * A i_k` over tuples of distinct indices is at most the norm of the
average over all tuples. See `AutoMath.WeakVarK2.Statement` for the definitions and for the source
of the inequality.

The target is its failure in the following cases:

* `61 ≤ k ≤ n ≤ d`;
* `k ≥ 95`, `n > (12 / 5) k - 22` and `d ≥ 3`;
* `61 ≤ k ≤ 94`, `n > (22 k - 84) / 9` and `d ≥ 3`;
* `k ≥ 2` and `n, d ≥ 2 ^ (31 k)`.

The bounds are written without subtraction. The second and the third range contain only pairs with
`k < n`. Nothing is claimed for other `k`, `n`, `d`.
-/

@[expose] public section

namespace AutoMath.WeakVarAllK

open AutoMath.WeakVarK2 (WeakVarHolds witnessVec)

/-- The inequality fails in the four ranges. -/
def TargetProp : Prop :=
  (∀ k n d : ℕ, 61 ≤ k → k ≤ n → n ≤ d → ¬ WeakVarHolds n k d) ∧
    (∀ k n d : ℕ, 95 ≤ k → 12 * k < 5 * n + 110 → 3 ≤ d → ¬ WeakVarHolds n k d) ∧
    (∀ k n d : ℕ, 61 ≤ k → k ≤ 94 → 22 * k < 9 * n + 84 → 3 ≤ d → ¬ WeakVarHolds n k d) ∧
    (∀ k n d : ℕ, 2 ≤ k → 2 ^ (31 * k) ≤ n → 2 ^ (31 * k) ≤ d → ¬ WeakVarHolds n k d)

/-- In every dimension `d ≥ 2` there are `n` positive semidefinite matrices no two of which
commute. -/
theorem exists_noncommuting (n d : ℕ) (hd : 2 ≤ d) :
    ∃ A : Fin n → Matrix (Fin d) (Fin d) ℝ,
      (∀ i, (A i).PosSemidef) ∧ ∀ i j, i ≠ j → A i * A j ≠ A j * A i := by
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
  refine ⟨fun i => Matrix.vecMulVec (witnessVec (e + 2) i) (star (witnessVec (e + 2) i)),
    fun i => Matrix.posSemidef_vecMulVec_self_star _, fun i j hij h => ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  rw [key, key] at h01
  simp only [witnessVec, Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false,
    one_mul] at h01
  norm_cast at h01
  have h' : (1 + (i : ℕ) * j) * j = (1 + (i : ℕ) * j) * i := by linarith
  exact hij (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega) h').symm)

/-- For `k ≤ n` and `2 ≤ d` the hypotheses of `WeakVarHolds n k d` are satisfied by `n` positive
semidefinite matrices no two of which commute, and there are `k`-tuples of distinct indices. In all
four ranges of the target `k ≤ n` and `2 ≤ d`, and each range contains a triple `(k, n, d)` with
`k < n`. -/
theorem hypotheses_nonvacuous :
    (∀ k n d : ℕ, k ≤ n → 2 ≤ d →
      (∃ A : Fin n → Matrix (Fin d) (Fin d) ℝ,
        (∀ i, (A i).PosSemidef) ∧ ∀ i j, i ≠ j → A i * A j ≠ A j * A i) ∧
        ∃ t : Fin k → Fin n, Function.Injective t) ∧
      (∀ k n : ℕ, 95 ≤ k → 12 * k < 5 * n + 110 → k < n) ∧
        (∀ k n : ℕ, 61 ≤ k → k ≤ 94 → 22 * k < 9 * n + 84 → k < n) ∧
          (∀ k n : ℕ, 2 ≤ k → 2 ^ (31 * k) ≤ n → k < n) ∧
            (∃ k n d : ℕ, 61 ≤ k ∧ k < n ∧ n ≤ d) ∧
              (∃ k n d : ℕ, 95 ≤ k ∧ 12 * k < 5 * n + 110 ∧ 3 ≤ d) ∧
                (∃ k n d : ℕ, 61 ≤ k ∧ k ≤ 94 ∧ 22 * k < 9 * n + 84 ∧ 3 ≤ d) ∧
                  ∃ k n d : ℕ, 2 ≤ k ∧ 2 ^ (31 * k) ≤ n ∧ 2 ^ (31 * k) ≤ d := by
  refine ⟨fun _ n d hk hd => ⟨exists_noncommuting n d hd, Fin.castLE hk, Fin.castLE_injective hk⟩,
    fun k n h1 h2 => by omega, fun k n h1 _ h2 => by omega, fun k n _ h => ?_,
    ⟨61, 62, 62, by norm_num⟩, ⟨95, 207, 3, by norm_num⟩, ⟨61, 140, 3, by norm_num⟩,
    ⟨2, 2 ^ 62, 2 ^ 62, by norm_num⟩⟩
  calc k < 2 ^ k := Nat.lt_two_pow_self
    _ ≤ 2 ^ (31 * k) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ n := h

end AutoMath.WeakVarAllK
