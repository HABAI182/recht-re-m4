module

public import AutoMath.WeakVarK2Pos.UPos0
public import AutoMath.WeakVarK2Pos.UPos1
public import AutoMath.WeakVarK2Pos.UWords0
public import AutoMath.WeakVarK2Pos.UWords1
public import AutoMath.WeakVarK2Pos.UWords2

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The certificate for `2 ≤ n ≤ 37` is valid
-/

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkU5_0 : walk (chkPoly certU) 4 1 [0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkU5_00
  · exact walkU5_01)

theorem walkU5_nil : walk (chkPoly certU) 5 0 [] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkU5_0)

theorem walkU6_01 : walk (chkPoly certU) 4 2 [0, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkU6_010
  · exact walkU6_011
  · exact walkU6_012)

theorem walkU6_0 : walk (chkPoly certU) 5 1 [0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkU6_00
  · exact walkU6_01)

theorem walkU6_nil : walk (chkPoly certU) 6 0 [] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkU6_0)

theorem walksU : ∀ l ≤ 6, walk (chkPoly certU) l 0 [] = true := by
  intro l hl
  interval_cases l
  · exact walkU0_nil
  · exact walkU1_nil
  · exact walkU2_nil
  · exact walkU3_nil
  · exact walkU4_nil
  · exact walkU5_nil
  · exact walkU6_nil

theorem validU {n : ℕ} (h2 : 2 ≤ n) (h37 : n ≤ 37) : Valid certU n (n : ℝ) 6 := by
  have ha : ((2 : ℤ) : ℝ) ≤ n := by exact_mod_cast h2
  have hb : (n : ℝ) ≤ (37 : ℤ) := by exact_mod_cast h37
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by
      decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, coef_of_poly walksU _⟩
  · simp [certU]
  · exact List.forall_mem_cons.mpr ⟨good_of_check 2 (by decide +kernel) (m := 2) (by decide +kernel)
      h2
      (by decide +kernel) (sub_nonneg.mpr ha) (posU0 ha hb), List.forall_mem_cons.mpr ⟨good_of_check
          2 (by decide +kernel) (m := 2) (by decide +kernel) h2
      (by decide +kernel) (sub_nonneg.mpr ha) (posU1 ha hb), List.forall_mem_nil _⟩⟩
  · exact List.forall_mem_cons.mpr ⟨good_of_check 2 (by decide +kernel) (m := 2) (by decide +kernel)
      h2
      (by decide +kernel) (sub_nonneg.mpr ha) (posU8 ha hb), List.forall_mem_nil _⟩
  · exact List.forall_mem_cons.mpr ⟨good_of_check 2 (by decide +kernel) (m := 2) (by decide +kernel)
      h2
      (by decide +kernel) (sub_nonneg.mpr ha) (posU9 ha hb), List.forall_mem_nil _⟩
  · exact List.forall_mem_cons.mpr ⟨good_of_check 2 (by decide +kernel) (m := 2) (by decide +kernel)
      h2
      (by decide +kernel) (sub_nonneg.mpr ha) (posU2 ha hb), List.forall_mem_cons.mpr ⟨good_of_check
          2 (by decide +kernel) (m := 2) (by decide +kernel) h2
      (by decide +kernel) (sub_nonneg.mpr ha) (posU3 ha hb), List.forall_mem_nil _⟩⟩
  · exact List.forall_mem_cons.mpr ⟨good_of_check 2 (by decide +kernel) (m := 2) (by decide +kernel)
      h2
      (by decide +kernel) (sub_nonneg.mpr ha) (posU4 ha hb), List.forall_mem_cons.mpr ⟨good_of_check
          2 (by decide +kernel) (m := 2) (by decide +kernel) h2
      (by decide +kernel) (sub_nonneg.mpr ha) (posU5 ha hb), List.forall_mem_nil _⟩⟩
  · exact List.forall_mem_cons.mpr ⟨good_of_check 2 (by decide +kernel) (m := 2) (by decide +kernel)
      h2
      (by decide +kernel) (sub_nonneg.mpr ha) (posU6 ha hb), List.forall_mem_cons.mpr ⟨good_of_check
          2 (by decide +kernel) (m := 2) (by decide +kernel) h2
      (by decide +kernel) (sub_nonneg.mpr ha) (posU7 ha hb), List.forall_mem_nil _⟩⟩

end AutoMath.WeakVarK2Pos
