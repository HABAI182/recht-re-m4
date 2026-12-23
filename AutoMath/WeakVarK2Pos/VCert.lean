module

public import AutoMath.WeakVarK2Pos.VPos0
public import AutoMath.WeakVarK2Pos.VWords0
public import AutoMath.WeakVarK2Pos.VWords1
public import AutoMath.WeakVarK2Pos.VWords2
public import AutoMath.WeakVarK2Pos.VWords3
public import AutoMath.WeakVarK2Pos.VWords4
public import AutoMath.WeakVarK2Pos.VWords5
public import AutoMath.WeakVarK2Pos.VWords6
public import AutoMath.WeakVarK2Pos.VWords7
public import AutoMath.WeakVarK2Pos.VWords8
public import AutoMath.WeakVarK2Pos.VWords9
public import AutoMath.WeakVarK2Pos.VWords10
public import AutoMath.WeakVarK2Pos.VWords11
public import AutoMath.WeakVarK2Pos.VWords12
public import AutoMath.WeakVarK2Pos.VWords13
public import AutoMath.WeakVarK2Pos.VWords14
public import AutoMath.WeakVarK2Pos.VWords15
public import AutoMath.WeakVarK2Pos.VWords16
public import AutoMath.WeakVarK2Pos.VWords17
public import AutoMath.WeakVarK2Pos.VWords18
public import AutoMath.WeakVarK2Pos.VWords19
public import AutoMath.WeakVarK2Pos.VWords20
public import AutoMath.WeakVarK2Pos.VWords21
public import AutoMath.WeakVarK2Pos.VWords22
public import AutoMath.WeakVarK2Pos.VWords23
public import AutoMath.WeakVarK2Pos.VWords24
public import AutoMath.WeakVarK2Pos.VWords25
public import AutoMath.WeakVarK2Pos.VWords26
public import AutoMath.WeakVarK2Pos.VWords27
public import AutoMath.WeakVarK2Pos.VWords28
public import AutoMath.WeakVarK2Pos.VWords29
public import AutoMath.WeakVarK2Pos.VWords30
public import AutoMath.WeakVarK2Pos.VWords31
public import AutoMath.WeakVarK2Pos.VWords32
public import AutoMath.WeakVarK2Pos.VWords33
public import AutoMath.WeakVarK2Pos.VWords34
public import AutoMath.WeakVarK2Pos.VWords35
public import AutoMath.WeakVarK2Pos.VWords36
public import AutoMath.WeakVarK2Pos.VWords37
public import AutoMath.WeakVarK2Pos.VWords38

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The certificate for `n = 38` is valid
-/

@[expose] public section

namespace AutoMath.WeakVarK2Pos

open AutoMath.RechtReL7Core

theorem walkV5_01 : walk (chkPoint certV) 3 2 [0, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV5_010
  · exact walkV5_011
  · exact walkV5_012)

theorem walkV5_0 : walk (chkPoint certV) 4 1 [0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV5_00
  · exact walkV5_01)

theorem walkV5_nil : walk (chkPoint certV) 5 0 [] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV5_0)

theorem walkV6_001 : walk (chkPoint certV) 3 2 [0, 0, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV6_0010
  · exact walkV6_0011
  · exact walkV6_0012)

theorem walkV6_00 : walk (chkPoint certV) 4 1 [0, 0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV6_000
  · exact walkV6_001)

theorem walkV6_010 : walk (chkPoint certV) 3 2 [0, 1, 0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV6_0100
  · exact walkV6_0101
  · exact walkV6_0102)

theorem walkV6_011 : walk (chkPoint certV) 3 2 [0, 1, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV6_0110
  · exact walkV6_0111
  · exact walkV6_0112)

theorem walkV6_012 : walk (chkPoint certV) 3 3 [0, 1, 2] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV6_0120
  · exact walkV6_0121
  · exact walkV6_0122
  · exact walkV6_0123)

theorem walkV6_01 : walk (chkPoint certV) 4 2 [0, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV6_010
  · exact walkV6_011
  · exact walkV6_012)

theorem walkV6_0 : walk (chkPoint certV) 5 1 [0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV6_00
  · exact walkV6_01)

theorem walkV6_nil : walk (chkPoint certV) 6 0 [] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV6_0)

theorem walkV7_000 : walk (chkPoint certV) 4 1 [0, 0, 0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_0000
  · exact walkV7_0001)

theorem walkV7_0012 : walk (chkPoint certV) 3 3 [0, 0, 1, 2] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_00120
  · exact walkV7_00121
  · exact walkV7_00122
  · exact walkV7_00123)

theorem walkV7_001 : walk (chkPoint certV) 4 2 [0, 0, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_0010
  · exact walkV7_0011
  · exact walkV7_0012)

theorem walkV7_00 : walk (chkPoint certV) 5 1 [0, 0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_000
  · exact walkV7_001)

theorem walkV7_0102 : walk (chkPoint certV) 3 3 [0, 1, 0, 2] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_01020
  · exact walkV7_01021
  · exact walkV7_01022
  · exact walkV7_01023)

theorem walkV7_010 : walk (chkPoint certV) 4 2 [0, 1, 0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_0100
  · exact walkV7_0101
  · exact walkV7_0102)

theorem walkV7_0112 : walk (chkPoint certV) 3 3 [0, 1, 1, 2] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_01120
  · exact walkV7_01121
  · exact walkV7_01122
  · exact walkV7_01123)

theorem walkV7_011 : walk (chkPoint certV) 4 2 [0, 1, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_0110
  · exact walkV7_0111
  · exact walkV7_0112)

theorem walkV7_0120 : walk (chkPoint certV) 3 3 [0, 1, 2, 0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_01200
  · exact walkV7_01201
  · exact walkV7_01202
  · exact walkV7_01203)

theorem walkV7_0121 : walk (chkPoint certV) 3 3 [0, 1, 2, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_01210
  · exact walkV7_01211
  · exact walkV7_01212
  · exact walkV7_01213)

theorem walkV7_0122 : walk (chkPoint certV) 3 3 [0, 1, 2, 2] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_01220
  · exact walkV7_01221
  · exact walkV7_01222
  · exact walkV7_01223)

theorem walkV7_0123 : walk (chkPoint certV) 3 4 [0, 1, 2, 3] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_01230
  · exact walkV7_01231
  · exact walkV7_01232
  · exact walkV7_01233
  · exact walkV7_01234)

theorem walkV7_012 : walk (chkPoint certV) 4 3 [0, 1, 2] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_0120
  · exact walkV7_0121
  · exact walkV7_0122
  · exact walkV7_0123)

theorem walkV7_01 : walk (chkPoint certV) 5 2 [0, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_010
  · exact walkV7_011
  · exact walkV7_012)

theorem walkV7_0 : walk (chkPoint certV) 6 1 [0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_00
  · exact walkV7_01)

theorem walkV7_nil : walk (chkPoint certV) 7 0 [] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV7_0)

theorem walkV8_0001 : walk (chkPoint certV) 4 2 [0, 0, 0, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_00010
  · exact walkV8_00011
  · exact walkV8_00012)

theorem walkV8_000 : walk (chkPoint certV) 5 1 [0, 0, 0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_0000
  · exact walkV8_0001)

theorem walkV8_0010 : walk (chkPoint certV) 4 2 [0, 0, 1, 0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_00100
  · exact walkV8_00101
  · exact walkV8_00102)

theorem walkV8_0011 : walk (chkPoint certV) 4 2 [0, 0, 1, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_00110
  · exact walkV8_00111
  · exact walkV8_00112)

theorem walkV8_00123 : walk (chkPoint certV) 3 4 [0, 0, 1, 2, 3] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_001230
  · exact walkV8_001231
  · exact walkV8_001232
  · exact walkV8_001233
  · exact walkV8_001234)

theorem walkV8_0012 : walk (chkPoint certV) 4 3 [0, 0, 1, 2] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_00120
  · exact walkV8_00121
  · exact walkV8_00122
  · exact walkV8_00123)

theorem walkV8_001 : walk (chkPoint certV) 5 2 [0, 0, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_0010
  · exact walkV8_0011
  · exact walkV8_0012)

theorem walkV8_00 : walk (chkPoint certV) 6 1 [0, 0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_000
  · exact walkV8_001)

theorem walkV8_0100 : walk (chkPoint certV) 4 2 [0, 1, 0, 0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_01000
  · exact walkV8_01001
  · exact walkV8_01002)

theorem walkV8_0101 : walk (chkPoint certV) 4 2 [0, 1, 0, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_01010
  · exact walkV8_01011
  · exact walkV8_01012)

theorem walkV8_01023 : walk (chkPoint certV) 3 4 [0, 1, 0, 2, 3] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_010230
  · exact walkV8_010231
  · exact walkV8_010232
  · exact walkV8_010233
  · exact walkV8_010234)

theorem walkV8_0102 : walk (chkPoint certV) 4 3 [0, 1, 0, 2] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_01020
  · exact walkV8_01021
  · exact walkV8_01022
  · exact walkV8_01023)

theorem walkV8_010 : walk (chkPoint certV) 5 2 [0, 1, 0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_0100
  · exact walkV8_0101
  · exact walkV8_0102)

theorem walkV8_0110 : walk (chkPoint certV) 4 2 [0, 1, 1, 0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_01100
  · exact walkV8_01101
  · exact walkV8_01102)

theorem walkV8_0111 : walk (chkPoint certV) 4 2 [0, 1, 1, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_01110
  · exact walkV8_01111
  · exact walkV8_01112)

theorem walkV8_01123 : walk (chkPoint certV) 3 4 [0, 1, 1, 2, 3] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_011230
  · exact walkV8_011231
  · exact walkV8_011232
  · exact walkV8_011233
  · exact walkV8_011234)

theorem walkV8_0112 : walk (chkPoint certV) 4 3 [0, 1, 1, 2] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_01120
  · exact walkV8_01121
  · exact walkV8_01122
  · exact walkV8_01123)

theorem walkV8_011 : walk (chkPoint certV) 5 2 [0, 1, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_0110
  · exact walkV8_0111
  · exact walkV8_0112)

theorem walkV8_01203 : walk (chkPoint certV) 3 4 [0, 1, 2, 0, 3] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_012030
  · exact walkV8_012031
  · exact walkV8_012032
  · exact walkV8_012033
  · exact walkV8_012034)

theorem walkV8_0120 : walk (chkPoint certV) 4 3 [0, 1, 2, 0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_01200
  · exact walkV8_01201
  · exact walkV8_01202
  · exact walkV8_01203)

theorem walkV8_01213 : walk (chkPoint certV) 3 4 [0, 1, 2, 1, 3] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_012130
  · exact walkV8_012131
  · exact walkV8_012132
  · exact walkV8_012133
  · exact walkV8_012134)

theorem walkV8_0121 : walk (chkPoint certV) 4 3 [0, 1, 2, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_01210
  · exact walkV8_01211
  · exact walkV8_01212
  · exact walkV8_01213)

theorem walkV8_01223 : walk (chkPoint certV) 3 4 [0, 1, 2, 2, 3] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_012230
  · exact walkV8_012231
  · exact walkV8_012232
  · exact walkV8_012233
  · exact walkV8_012234)

theorem walkV8_0122 : walk (chkPoint certV) 4 3 [0, 1, 2, 2] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_01220
  · exact walkV8_01221
  · exact walkV8_01222
  · exact walkV8_01223)

theorem walkV8_01230 : walk (chkPoint certV) 3 4 [0, 1, 2, 3, 0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_012300
  · exact walkV8_012301
  · exact walkV8_012302
  · exact walkV8_012303
  · exact walkV8_012304)

theorem walkV8_01231 : walk (chkPoint certV) 3 4 [0, 1, 2, 3, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_012310
  · exact walkV8_012311
  · exact walkV8_012312
  · exact walkV8_012313
  · exact walkV8_012314)

theorem walkV8_01232 : walk (chkPoint certV) 3 4 [0, 1, 2, 3, 2] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_012320
  · exact walkV8_012321
  · exact walkV8_012322
  · exact walkV8_012323
  · exact walkV8_012324)

theorem walkV8_01233 : walk (chkPoint certV) 3 4 [0, 1, 2, 3, 3] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_012330
  · exact walkV8_012331
  · exact walkV8_012332
  · exact walkV8_012333
  · exact walkV8_012334)

theorem walkV8_01234 : walk (chkPoint certV) 3 5 [0, 1, 2, 3, 4] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_012340
  · exact walkV8_012341
  · exact walkV8_012342
  · exact walkV8_012343
  · exact walkV8_012344
  · exact walkV8_012345)

theorem walkV8_0123 : walk (chkPoint certV) 4 4 [0, 1, 2, 3] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_01230
  · exact walkV8_01231
  · exact walkV8_01232
  · exact walkV8_01233
  · exact walkV8_01234)

theorem walkV8_012 : walk (chkPoint certV) 5 3 [0, 1, 2] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_0120
  · exact walkV8_0121
  · exact walkV8_0122
  · exact walkV8_0123)

theorem walkV8_01 : walk (chkPoint certV) 6 2 [0, 1] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_010
  · exact walkV8_011
  · exact walkV8_012)

theorem walkV8_0 : walk (chkPoint certV) 7 1 [0] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_00
  · exact walkV8_01)

theorem walkV8_nil : walk (chkPoint certV) 8 0 [] = true := walk_succ (by
  intro x hx
  interval_cases x
  · exact walkV8_0)

theorem walksV : ∀ l ≤ 8, walk (chkPoint certV) l 0 [] = true := by
  intro l hl
  interval_cases l
  · exact walkV0_nil
  · exact walkV1_nil
  · exact walkV2_nil
  · exact walkV3_nil
  · exact walkV4_nil
  · exact walkV5_nil
  · exact walkV6_nil
  · exact walkV7_nil
  · exact walkV8_nil

theorem validV : Valid certV 38 0 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by
      decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, coef_of_point walksV⟩
  · norm_num [certV]
  · exact List.forall_mem_nil _
  · exact List.forall_mem_cons.mpr ⟨good_of_check 0 (by decide +kernel) (m := 38) (by
      decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV11), List.forall_mem_cons.mpr ⟨good_of_check 0 (by
          decide +kernel) (m := 38) (by decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV12), List.forall_mem_cons.mpr ⟨good_of_check 0 (by
          decide +kernel) (m := 38) (by decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV13), List.forall_mem_cons.mpr ⟨good_of_check 0 (by
          decide +kernel) (m := 38) (by decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV14), List.forall_mem_cons.mpr ⟨good_of_check 0 (by
          decide +kernel) (m := 38) (by decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV15), List.forall_mem_cons.mpr ⟨good_of_check 0 (by
          decide +kernel) (m := 38) (by decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV16), List.forall_mem_cons.mpr ⟨good_of_check 0 (by
          decide +kernel) (m := 38) (by decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV17), List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩
  · exact List.forall_mem_nil _
  · exact List.forall_mem_cons.mpr ⟨good_of_check 0 (by decide +kernel) (m := 38) (by
      decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV0), List.forall_mem_cons.mpr ⟨good_of_check 0 (by
          decide +kernel) (m := 38) (by decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV1), List.forall_mem_nil _⟩⟩
  · exact List.forall_mem_cons.mpr ⟨good_of_check 0 (by decide +kernel) (m := 38) (by
      decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV2), List.forall_mem_cons.mpr ⟨good_of_check 0 (by
          decide +kernel) (m := 38) (by decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV3), List.forall_mem_nil _⟩⟩
  · exact List.forall_mem_cons.mpr ⟨good_of_check 0 (by decide +kernel) (m := 38) (by
      decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV4), List.forall_mem_cons.mpr ⟨good_of_check 0 (by
          decide +kernel) (m := 38) (by decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV5), List.forall_mem_cons.mpr ⟨good_of_check 0 (by
          decide +kernel) (m := 38) (by decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV6), List.forall_mem_cons.mpr ⟨good_of_check 0 (by
          decide +kernel) (m := 38) (by decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV7), List.forall_mem_cons.mpr ⟨good_of_check 0 (by
          decide +kernel) (m := 38) (by decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV8), List.forall_mem_cons.mpr ⟨good_of_check 0 (by
          decide +kernel) (m := 38) (by decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV9), List.forall_mem_cons.mpr ⟨good_of_check 0 (by
          decide +kernel) (m := 38) (by decide +kernel) le_rfl
      (by decide +kernel) (by norm_num) (posV10), List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩

end AutoMath.WeakVarK2Pos
