module

public import AutoMath.WeakVarAllK.RowSound

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The rows `140 ≤ n ≤ 285` for `61 ≤ k ≤ 86`
-/

@[expose] public section

-- Checking one theorem at a time keeps the memory use small.
set_option Elab.async false

namespace AutoMath.WeakVarAllK

open AutoMath.WeakVarK2 (WeakVarHolds)

/-- The rows `n = 140 + i` for `a ≤ i < a + 16`. The largest `k ≤ 86` with `22 k < 9 n + 84` is
`min 86 ((9 n + 83) / 22)`. -/
def rowsFrom (a : ℕ) : Bool :=
  (List.range 16).all fun j => rowOk (138 + (a + j)) (1065 - 98200 / (138 + (a + j)))
    (min 86 ((9 * (a + j) + 1343) / 22))

theorem rows_0 : rowsFrom 0 = true := by decide +kernel

theorem rows_1 : rowsFrom 16 = true := by decide +kernel

theorem rows_2 : rowsFrom 32 = true := by decide +kernel

theorem rows_3 : rowsFrom 48 = true := by decide +kernel

theorem rows_4 : rowsFrom 64 = true := by decide +kernel

theorem rows_5 : rowsFrom 80 = true := by decide +kernel

theorem rows_6 : rowsFrom 96 = true := by decide +kernel

theorem rows_7 : rowsFrom 112 = true := by decide +kernel

theorem rows_8 : rowsFrom 128 = true := by decide +kernel

theorem rows_9 : rowsFrom 144 = true := by decide +kernel

theorem rowsFrom_ok : ∀ b < 10, rowsFrom (16 * b) = true
  | 0, _ => rows_0
  | 1, _ => rows_1
  | 2, _ => rows_2
  | 3, _ => rows_3
  | 4, _ => rows_4
  | 5, _ => rows_5
  | 6, _ => rows_6
  | 7, _ => rows_7
  | 8, _ => rows_8
  | 9, _ => rows_9

/-- Failure for `61 ≤ k ≤ 86` and `n ≤ 285`. -/
theorem not_holds_middle_small {k n d : ℕ} (hk : 61 ≤ k) (hk' : k ≤ 86) (h : 22 * k < 9 * n + 84)
    (hn : n ≤ 285) (hd : 3 ≤ d) : ¬ WeakVarHolds n k d := by
  obtain ⟨i, rfl⟩ : ∃ i, n = 138 + i + 2 := ⟨n - 140, by omega⟩
  have h1 := List.all_eq_true.mp (rowsFrom_ok (i / 16) (by omega)) (i % 16)
    (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rw [Nat.div_add_mod] at h1
  exact row_sound h1 hk (le_min hk' (by omega)) hd

end AutoMath.WeakVarAllK
