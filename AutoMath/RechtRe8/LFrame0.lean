module

public import AutoMath.RechtReP0Core.Patterns
public import AutoMath.RechtRe8.LStar0P0
public import AutoMath.RechtRe8.LStar0P1
public import AutoMath.RechtRe8.LStar0P2
public import AutoMath.RechtRe8.LStar0P3
public import AutoMath.RechtRe8.LStar0P4
public import AutoMath.RechtRe8.LStar0P5
public import AutoMath.RechtRe8.LStar0P6
public import AutoMath.RechtRe8.LStar0P7
public import AutoMath.RechtRe8.LStar0P8
public import AutoMath.RechtRe8.LStar0P9
public import AutoMath.RechtRe8.LStar0P10
public import AutoMath.RechtRe8.LStar0P11
public import AutoMath.RechtRe8.LStar0P12
public import AutoMath.RechtRe8.LStar0P13
public import AutoMath.RechtRe8.LStar0P14
public import AutoMath.RechtRe8.LStar0P15
public import AutoMath.RechtRe8.LStar0P16

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The frame identity with 0 marked letters, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star0_23_h0 :
    starPre t0 D0 levs0 14 0 3 [[0, 1]] = true :=
  starPre_of_prefix 1 2 (star0_23_h0_0) (by decide +kernel)

theorem star0_24_h0 :
    starPre t0 D0 levs0 14 0 4 [[0, 1]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star0_24_h0_0 <| starSuf_append star0_24_h0_1 <|
    starSuf_append star0_24_h0_2 <| star0_24_h0_3) (by decide +kernel)

theorem star0_33_h0 :
    starPre t0 D0 levs0 14 0 3 [[0, 1, 2]] = true :=
  starPre_of_prefix 1 2 (starSuf_append star0_33_h0_0 <| starSuf_append star0_33_h0_1 <|
    star0_33_h0_2) (by decide +kernel)

theorem star0_34_h0 :
    starPre t0 D0 levs0 14 0 4 [[0, 1, 2]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star0_34_h0_0 <| starSuf_append star0_34_h0_1 <|
    starSuf_append star0_34_h0_2 <| starSuf_append star0_34_h0_3 <| starSuf_append star0_34_h0_4
    <| starSuf_append star0_34_h0_5 <| starSuf_append star0_34_h0_6 <| starSuf_append
    star0_34_h0_7 <| starSuf_append star0_34_h0_8 <| star0_34_h0_9) (by decide +kernel)

theorem star0_43_h0 :
    starPre t0 D0 levs0 14 0 3 [[0, 1, 2, 3]] = true :=
  starPre_of_prefix 1 2 (starSuf_append star0_43_h0_0 <| starSuf_append star0_43_h0_1 <|
    starSuf_append star0_43_h0_2 <| starSuf_append star0_43_h0_3 <| star0_43_h0_4) (by
    decide +kernel)

theorem star0_44_h0 :
    starPre t0 D0 levs0 14 0 4 [[0, 1, 2, 3]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star0_44_h0_0 <| starSuf_append star0_44_h0_1 <|
    starSuf_append star0_44_h0_2 <| starSuf_append star0_44_h0_3 <| starSuf_append star0_44_h0_4
    <| starSuf_append star0_44_h0_5 <| starSuf_append star0_44_h0_6 <| starSuf_append
    star0_44_h0_7 <| starSuf_append star0_44_h0_8 <| starSuf_append star0_44_h0_9 <|
    starSuf_append star0_44_h0_10 <| starSuf_append star0_44_h0_11 <| starSuf_append
    star0_44_h0_12 <| starSuf_append star0_44_h0_13 <| starSuf_append star0_44_h0_14 <|
    starSuf_append star0_44_h0_15 <| starSuf_append star0_44_h0_16 <| starSuf_append
    star0_44_h0_17 <| starSuf_append star0_44_h0_18 <| starSuf_append star0_44_h0_19 <|
    star0_44_h0_20) (by decide +kernel)

theorem star0 : StarP t0 D0 levs0 14 0 4 := by
  intro i hi j hj
  interval_cases i <;> interval_cases j
  · exact starPre_perm (star0_00_0) (by decide +kernel)
  · exact starPre_perm (star0_01_0) (by decide +kernel)
  · exact starPre_perm (star0_02_0) (by decide +kernel)
  · exact starPre_perm (star0_03_0) (by decide +kernel)
  · exact starPre_perm (star0_04_0) (by decide +kernel)
  · exact starPre_perm (star0_10_0) (by decide +kernel)
  · exact starPre_perm (star0_11_0) (by decide +kernel)
  · exact starPre_perm (star0_12_0) (by decide +kernel)
  · exact starPre_perm (star0_13_0) (by decide +kernel)
  · exact starPre_perm (star0_14_0) (by decide +kernel)
  · exact starPre_perm (star0_20_0) (by decide +kernel)
  · exact starPre_perm (star0_21_0) (by decide +kernel)
  · exact starPre_perm (star0_22_0) (by decide +kernel)
  · exact starPre_perm (starPre_append star0_23_0 <| star0_23_h0) (by decide +kernel)
  · exact starPre_perm (starPre_append star0_24_0 <| star0_24_h0) (by decide +kernel)
  · exact starPre_perm (star0_30_0) (by decide +kernel)
  · exact starPre_perm (star0_31_0) (by decide +kernel)
  · exact starPre_perm (star0_32_0) (by decide +kernel)
  · exact starPre_perm (starPre_append star0_33_0 <| star0_33_h0) (by decide +kernel)
  · exact starPre_perm (starPre_append star0_34_0 <| star0_34_h0) (by decide +kernel)
  · exact starPre_perm (star0_40_0) (by decide +kernel)
  · exact starPre_perm (star0_41_0) (by decide +kernel)
  · exact starPre_perm (star0_42_0) (by decide +kernel)
  · exact starPre_perm (starPre_append star0_43_0 <| starPre_append star0_43_1 <| star0_43_h0) (by
    decide +kernel)
  · exact starPre_perm (starPre_append star0_44_0 <| starPre_append star0_44_1 <| starPre_append
    star0_44_2 <| starPre_append star0_44_3 <| starPre_append star0_44_4 <| starPre_append
    star0_44_5 <| starPre_append star0_44_6 <| star0_44_h0) (by decide +kernel)

end AutoMath.RechtRe8.L
