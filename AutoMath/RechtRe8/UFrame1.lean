module

public import AutoMath.RechtReP0Core.Patterns
public import AutoMath.RechtRe8.UStar1P0
public import AutoMath.RechtRe8.UStar1P1
public import AutoMath.RechtRe8.UStar1P2
public import AutoMath.RechtRe8.UStar1P3
public import AutoMath.RechtRe8.UStar1P4
public import AutoMath.RechtRe8.UStar1P5
public import AutoMath.RechtRe8.UStar1P6
public import AutoMath.RechtRe8.UStar1P7
public import AutoMath.RechtRe8.UStar1P8
public import AutoMath.RechtRe8.UStar1P9
public import AutoMath.RechtRe8.UStar1P10
public import AutoMath.RechtRe8.UStar1P11
public import AutoMath.RechtRe8.UStar1P12
public import AutoMath.RechtRe8.UStar1P13
public import AutoMath.RechtRe8.UStar1P14
public import AutoMath.RechtRe8.UStar1P15
public import AutoMath.RechtRe8.UStar1P16
public import AutoMath.RechtRe8.UStar1P17
public import AutoMath.RechtRe8.UStar1P18
public import AutoMath.RechtRe8.UStar1P19
public import AutoMath.RechtRe8.UStar1P20
public import AutoMath.RechtRe8.UStar1P21
public import AutoMath.RechtRe8.UStar1P22
public import AutoMath.RechtRe8.UStar1P23
public import AutoMath.RechtRe8.UStar1P24
public import AutoMath.RechtRe8.UStar1P25
public import AutoMath.RechtRe8.UStar1P26
public import AutoMath.RechtRe8.UStar1P27
public import AutoMath.RechtRe8.UStar1P28
public import AutoMath.RechtRe8.UStar1P29
public import AutoMath.RechtRe8.UStar1P30
public import AutoMath.RechtRe8.UStar1P31
public import AutoMath.RechtRe8.UStar1P32
public import AutoMath.RechtRe8.UStar1P33
public import AutoMath.RechtRe8.UStar1P34
public import AutoMath.RechtRe8.UStar1P35
public import AutoMath.RechtRe8.UStar1P36
public import AutoMath.RechtRe8.UStar1P37
public import AutoMath.RechtRe8.UStar1P38
public import AutoMath.RechtRe8.UStar1P39
public import AutoMath.RechtRe8.UStar1P40
public import AutoMath.RechtRe8.UStar1P41
public import AutoMath.RechtRe8.UStar1P42
public import AutoMath.RechtRe8.UStar1P43
public import AutoMath.RechtRe8.UStar1P44
public import AutoMath.RechtRe8.UStar1P45
public import AutoMath.RechtRe8.UStar1P46
public import AutoMath.RechtRe8.UStar1P47
public import AutoMath.RechtRe8.UStar1P48
public import AutoMath.RechtRe8.UStar1P49
public import AutoMath.RechtRe8.UStar1P50
public import AutoMath.RechtRe8.UStar1P51
public import AutoMath.RechtRe8.UStar1P52
public import AutoMath.RechtRe8.UStar1P53
public import AutoMath.RechtRe8.UStar1P54
public import AutoMath.RechtRe8.UStar1P55
public import AutoMath.RechtRe8.UStar1P56
public import AutoMath.RechtRe8.UStar1P57
public import AutoMath.RechtRe8.UStar1P58
public import AutoMath.RechtRe8.UStar1P59
public import AutoMath.RechtRe8.UStar1P60
public import AutoMath.RechtRe8.UStar1P61
public import AutoMath.RechtRe8.UStar1P62
public import AutoMath.RechtRe8.UStar1P63
public import AutoMath.RechtRe8.UStar1P64
public import AutoMath.RechtRe8.UStar1P65
public import AutoMath.RechtRe8.UStar1P66
public import AutoMath.RechtRe8.UStar1P67
public import AutoMath.RechtRe8.UStar1P68
public import AutoMath.RechtRe8.UStar1P69
public import AutoMath.RechtRe8.UStar1P70
public import AutoMath.RechtRe8.UStar1P71
public import AutoMath.RechtRe8.UStar1P72
public import AutoMath.RechtRe8.UStar1P73
public import AutoMath.RechtRe8.UStar1P74
public import AutoMath.RechtRe8.UStar1P75
public import AutoMath.RechtRe8.UStar1P76
public import AutoMath.RechtRe8.UStar1P77
public import AutoMath.RechtRe8.UStar1P78
public import AutoMath.RechtRe8.UStar1P79
public import AutoMath.RechtRe8.UStar1P80
public import AutoMath.RechtRe8.UStar1P81
public import AutoMath.RechtRe8.UStar1P82
public import AutoMath.RechtRe8.UStar1P83
public import AutoMath.RechtRe8.UStar1P84
public import AutoMath.RechtRe8.UStar1P85
public import AutoMath.RechtRe8.UStar1P86
public import AutoMath.RechtRe8.UStar1P87
public import AutoMath.RechtRe8.UStar1P88
public import AutoMath.RechtRe8.UStar1P89
public import AutoMath.RechtRe8.UStar1P90

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The frame identity with 1 marked letters, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem star1_23_h0 :
    starPre t1 D1 levs1 11 1 3 [[0, 1]] = true :=
  starPre_of_prefix 1 2 (star1_23_h0_0) (by decide +kernel)

theorem star1_23_h1 :
    starPre t1 D1 levs1 11 1 3 [[1, 0]] = true :=
  starPre_of_prefix 1 2 (star1_23_h1_0) (by decide +kernel)

theorem star1_23_h2 :
    starPre t1 D1 levs1 11 1 3 [[1, 2]] = true :=
  starPre_of_prefix 1 2 (starSuf_append star1_23_h2_0 <| starSuf_append star1_23_h2_1 <|
    star1_23_h2_2) (by decide +kernel)

theorem star1_24_h0 :
    starPre t1 D1 levs1 11 1 4 [[0, 1]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star1_24_h0_0 <| starSuf_append star1_24_h0_1 <|
    starSuf_append star1_24_h0_2 <| star1_24_h0_3) (by decide +kernel)

theorem star1_24_h1 :
    starPre t1 D1 levs1 11 1 4 [[1, 0]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star1_24_h1_0 <| starSuf_append star1_24_h1_1 <|
    starSuf_append star1_24_h1_2 <| star1_24_h1_3) (by decide +kernel)

theorem star1_24_h2 :
    starPre t1 D1 levs1 11 1 4 [[1, 2]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star1_24_h2_0 <| starSuf_append star1_24_h2_1 <|
    starSuf_append star1_24_h2_2 <| starSuf_append star1_24_h2_3 <| starSuf_append star1_24_h2_4
    <| starSuf_append star1_24_h2_5 <| starSuf_append star1_24_h2_6 <| starSuf_append
    star1_24_h2_7 <| starSuf_append star1_24_h2_8 <| star1_24_h2_9) (by decide +kernel)

theorem star1_33_h0 :
    starPre t1 D1 levs1 11 1 3 [[0, 1, 2]] = true :=
  starPre_of_prefix 1 2 (starSuf_append star1_33_h0_0 <| starSuf_append star1_33_h0_1 <|
    star1_33_h0_2) (by decide +kernel)

theorem star1_33_h1 :
    starPre t1 D1 levs1 11 1 3 [[1, 0, 2]] = true :=
  starPre_of_prefix 1 2 (starSuf_append star1_33_h1_0 <| starSuf_append star1_33_h1_1 <|
    star1_33_h1_2) (by decide +kernel)

theorem star1_33_h2 :
    starPre t1 D1 levs1 11 1 3 [[1, 2, 0]] = true :=
  starPre_of_prefix 1 2 (starSuf_append star1_33_h2_0 <| starSuf_append star1_33_h2_1 <|
    star1_33_h2_2) (by decide +kernel)

theorem star1_33_h3 :
    starPre t1 D1 levs1 11 1 3 [[1, 2, 3]] = true :=
  starPre_of_prefix 1 2 (starSuf_append star1_33_h3_0 <| starSuf_append star1_33_h3_1 <|
    starSuf_append star1_33_h3_2 <| starSuf_append star1_33_h3_3 <| star1_33_h3_4) (by
    decide +kernel)

theorem star1_34_h0 :
    starPre t1 D1 levs1 11 1 4 [[0, 1, 2]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star1_34_h0_0 <| starSuf_append star1_34_h0_1 <|
    starSuf_append star1_34_h0_2 <| starSuf_append star1_34_h0_3 <| starSuf_append star1_34_h0_4
    <| starSuf_append star1_34_h0_5 <| starSuf_append star1_34_h0_6 <| starSuf_append
    star1_34_h0_7 <| starSuf_append star1_34_h0_8 <| star1_34_h0_9) (by decide +kernel)

theorem star1_34_h1 :
    starPre t1 D1 levs1 11 1 4 [[1, 0, 2]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star1_34_h1_0 <| starSuf_append star1_34_h1_1 <|
    starSuf_append star1_34_h1_2 <| starSuf_append star1_34_h1_3 <| starSuf_append star1_34_h1_4
    <| starSuf_append star1_34_h1_5 <| starSuf_append star1_34_h1_6 <| starSuf_append
    star1_34_h1_7 <| starSuf_append star1_34_h1_8 <| star1_34_h1_9) (by decide +kernel)

theorem star1_34_h2 :
    starPre t1 D1 levs1 11 1 4 [[1, 2, 0]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star1_34_h2_0 <| starSuf_append star1_34_h2_1 <|
    starSuf_append star1_34_h2_2 <| starSuf_append star1_34_h2_3 <| starSuf_append star1_34_h2_4
    <| starSuf_append star1_34_h2_5 <| starSuf_append star1_34_h2_6 <| starSuf_append
    star1_34_h2_7 <| starSuf_append star1_34_h2_8 <| star1_34_h2_9) (by decide +kernel)

theorem star1_34_h3 :
    starPre t1 D1 levs1 11 1 4 [[1, 2, 3]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star1_34_h3_0 <| starSuf_append star1_34_h3_1 <|
    starSuf_append star1_34_h3_2 <| starSuf_append star1_34_h3_3 <| starSuf_append star1_34_h3_4
    <| starSuf_append star1_34_h3_5 <| starSuf_append star1_34_h3_6 <| starSuf_append
    star1_34_h3_7 <| starSuf_append star1_34_h3_8 <| starSuf_append star1_34_h3_9 <|
    starSuf_append star1_34_h3_10 <| starSuf_append star1_34_h3_11 <| starSuf_append
    star1_34_h3_12 <| starSuf_append star1_34_h3_13 <| starSuf_append star1_34_h3_14 <|
    starSuf_append star1_34_h3_15 <| starSuf_append star1_34_h3_16 <| starSuf_append
    star1_34_h3_17 <| starSuf_append star1_34_h3_18 <| starSuf_append star1_34_h3_19 <|
    star1_34_h3_20) (by decide +kernel)

theorem star1_43_h0 :
    starPre t1 D1 levs1 11 1 3 [[0, 1, 2, 3]] = true :=
  starPre_of_prefix 1 2 (starSuf_append star1_43_h0_0 <| starSuf_append star1_43_h0_1 <|
    starSuf_append star1_43_h0_2 <| starSuf_append star1_43_h0_3 <| star1_43_h0_4) (by
    decide +kernel)

theorem star1_43_h1 :
    starPre t1 D1 levs1 11 1 3 [[1, 0, 2, 3]] = true :=
  starPre_of_prefix 1 2 (starSuf_append star1_43_h1_0 <| starSuf_append star1_43_h1_1 <|
    starSuf_append star1_43_h1_2 <| starSuf_append star1_43_h1_3 <| star1_43_h1_4) (by
    decide +kernel)

theorem star1_43_h2 :
    starPre t1 D1 levs1 11 1 3 [[1, 2, 0, 3]] = true :=
  starPre_of_prefix 1 2 (starSuf_append star1_43_h2_0 <| starSuf_append star1_43_h2_1 <|
    starSuf_append star1_43_h2_2 <| starSuf_append star1_43_h2_3 <| star1_43_h2_4) (by
    decide +kernel)

theorem star1_43_h3 :
    starPre t1 D1 levs1 11 1 3 [[1, 2, 3, 0]] = true :=
  starPre_of_prefix 1 2 (starSuf_append star1_43_h3_0 <| starSuf_append star1_43_h3_1 <|
    starSuf_append star1_43_h3_2 <| starSuf_append star1_43_h3_3 <| star1_43_h3_4) (by
    decide +kernel)

theorem star1_43_h4 :
    starPre t1 D1 levs1 11 1 3 [[1, 2, 3, 4]] = true :=
  starPre_of_prefix 1 2 (starSuf_append star1_43_h4_0 <| starSuf_append star1_43_h4_1 <|
    starSuf_append star1_43_h4_2 <| starSuf_append star1_43_h4_3 <| starSuf_append star1_43_h4_4
    <| star1_43_h4_5) (by decide +kernel)

theorem star1_44_h0 :
    starPre t1 D1 levs1 11 1 4 [[0, 1, 2, 3]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star1_44_h0_0 <| starSuf_append star1_44_h0_1 <|
    starSuf_append star1_44_h0_2 <| starSuf_append star1_44_h0_3 <| starSuf_append star1_44_h0_4
    <| starSuf_append star1_44_h0_5 <| starSuf_append star1_44_h0_6 <| starSuf_append
    star1_44_h0_7 <| starSuf_append star1_44_h0_8 <| starSuf_append star1_44_h0_9 <|
    starSuf_append star1_44_h0_10 <| starSuf_append star1_44_h0_11 <| starSuf_append
    star1_44_h0_12 <| starSuf_append star1_44_h0_13 <| starSuf_append star1_44_h0_14 <|
    starSuf_append star1_44_h0_15 <| starSuf_append star1_44_h0_16 <| starSuf_append
    star1_44_h0_17 <| starSuf_append star1_44_h0_18 <| starSuf_append star1_44_h0_19 <|
    star1_44_h0_20) (by decide +kernel)

theorem star1_44_h1 :
    starPre t1 D1 levs1 11 1 4 [[1, 0, 2, 3]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star1_44_h1_0 <| starSuf_append star1_44_h1_1 <|
    starSuf_append star1_44_h1_2 <| starSuf_append star1_44_h1_3 <| starSuf_append star1_44_h1_4
    <| starSuf_append star1_44_h1_5 <| starSuf_append star1_44_h1_6 <| starSuf_append
    star1_44_h1_7 <| starSuf_append star1_44_h1_8 <| starSuf_append star1_44_h1_9 <|
    starSuf_append star1_44_h1_10 <| starSuf_append star1_44_h1_11 <| starSuf_append
    star1_44_h1_12 <| starSuf_append star1_44_h1_13 <| starSuf_append star1_44_h1_14 <|
    starSuf_append star1_44_h1_15 <| starSuf_append star1_44_h1_16 <| starSuf_append
    star1_44_h1_17 <| starSuf_append star1_44_h1_18 <| starSuf_append star1_44_h1_19 <|
    star1_44_h1_20) (by decide +kernel)

theorem star1_44_h2 :
    starPre t1 D1 levs1 11 1 4 [[1, 2, 0, 3]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star1_44_h2_0 <| starSuf_append star1_44_h2_1 <|
    starSuf_append star1_44_h2_2 <| starSuf_append star1_44_h2_3 <| starSuf_append star1_44_h2_4
    <| starSuf_append star1_44_h2_5 <| starSuf_append star1_44_h2_6 <| starSuf_append
    star1_44_h2_7 <| starSuf_append star1_44_h2_8 <| starSuf_append star1_44_h2_9 <|
    starSuf_append star1_44_h2_10 <| starSuf_append star1_44_h2_11 <| starSuf_append
    star1_44_h2_12 <| starSuf_append star1_44_h2_13 <| starSuf_append star1_44_h2_14 <|
    starSuf_append star1_44_h2_15 <| starSuf_append star1_44_h2_16 <| starSuf_append
    star1_44_h2_17 <| starSuf_append star1_44_h2_18 <| starSuf_append star1_44_h2_19 <|
    star1_44_h2_20) (by decide +kernel)

theorem star1_44_h3 :
    starPre t1 D1 levs1 11 1 4 [[1, 2, 3, 0]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star1_44_h3_0 <| starSuf_append star1_44_h3_1 <|
    starSuf_append star1_44_h3_2 <| starSuf_append star1_44_h3_3 <| starSuf_append star1_44_h3_4
    <| starSuf_append star1_44_h3_5 <| starSuf_append star1_44_h3_6 <| starSuf_append
    star1_44_h3_7 <| starSuf_append star1_44_h3_8 <| starSuf_append star1_44_h3_9 <|
    starSuf_append star1_44_h3_10 <| starSuf_append star1_44_h3_11 <| starSuf_append
    star1_44_h3_12 <| starSuf_append star1_44_h3_13 <| starSuf_append star1_44_h3_14 <|
    starSuf_append star1_44_h3_15 <| starSuf_append star1_44_h3_16 <| starSuf_append
    star1_44_h3_17 <| starSuf_append star1_44_h3_18 <| starSuf_append star1_44_h3_19 <|
    star1_44_h3_20) (by decide +kernel)

theorem star1_44_h4 :
    starPre t1 D1 levs1 11 1 4 [[1, 2, 3, 4]] = true :=
  starPre_of_prefix 2 2 (starSuf_append star1_44_h4_0 <| starSuf_append star1_44_h4_1 <|
    starSuf_append star1_44_h4_2 <| starSuf_append star1_44_h4_3 <| starSuf_append star1_44_h4_4
    <| starSuf_append star1_44_h4_5 <| starSuf_append star1_44_h4_6 <| starSuf_append
    star1_44_h4_7 <| starSuf_append star1_44_h4_8 <| starSuf_append star1_44_h4_9 <|
    starSuf_append star1_44_h4_10 <| starSuf_append star1_44_h4_11 <| starSuf_append
    star1_44_h4_12 <| starSuf_append star1_44_h4_13 <| starSuf_append star1_44_h4_14 <|
    starSuf_append star1_44_h4_15 <| starSuf_append star1_44_h4_16 <| starSuf_append
    star1_44_h4_17 <| starSuf_append star1_44_h4_18 <| starSuf_append star1_44_h4_19 <|
    starSuf_append star1_44_h4_20 <| starSuf_append star1_44_h4_21 <| starSuf_append
    star1_44_h4_22 <| starSuf_append star1_44_h4_23 <| starSuf_append star1_44_h4_24 <|
    starSuf_append star1_44_h4_25 <| starSuf_append star1_44_h4_26 <| starSuf_append
    star1_44_h4_27 <| starSuf_append star1_44_h4_28 <| starSuf_append star1_44_h4_29 <|
    starSuf_append star1_44_h4_30 <| star1_44_h4_31) (by decide +kernel)

theorem star1 : StarP t1 D1 levs1 11 1 4 := by
  intro i hi j hj
  interval_cases i <;> interval_cases j
  · exact starPre_perm (star1_00_0) (by decide +kernel)
  · exact starPre_perm (star1_01_0) (by decide +kernel)
  · exact starPre_perm (star1_02_0) (by decide +kernel)
  · exact starPre_perm (star1_03_0) (by decide +kernel)
  · exact starPre_perm (star1_04_0) (by decide +kernel)
  · exact starPre_perm (star1_10_0) (by decide +kernel)
  · exact starPre_perm (star1_11_0) (by decide +kernel)
  · exact starPre_perm (star1_12_0) (by decide +kernel)
  · exact starPre_perm (star1_13_0) (by decide +kernel)
  · exact starPre_perm (starPre_append star1_14_0 <| star1_14_1) (by decide +kernel)
  · exact starPre_perm (star1_20_0) (by decide +kernel)
  · exact starPre_perm (star1_21_0) (by decide +kernel)
  · exact starPre_perm (star1_22_0) (by decide +kernel)
  · exact starPre_perm (starPre_append star1_23_0 <| starPre_append star1_23_h0 <| starPre_append
    star1_23_h1 <| star1_23_h2) (by decide +kernel)
  · exact starPre_perm (starPre_append star1_24_0 <| starPre_append star1_24_h0 <| starPre_append
    star1_24_h1 <| star1_24_h2) (by decide +kernel)
  · exact starPre_perm (star1_30_0) (by decide +kernel)
  · exact starPre_perm (star1_31_0) (by decide +kernel)
  · exact starPre_perm (star1_32_0) (by decide +kernel)
  · exact starPre_perm (starPre_append star1_33_0 <| starPre_append star1_33_h0 <| starPre_append
    star1_33_h1 <| starPre_append star1_33_h2 <| star1_33_h3) (by decide +kernel)
  · exact starPre_perm (starPre_append star1_34_0 <| starPre_append star1_34_1 <| starPre_append
    star1_34_2 <| starPre_append star1_34_3 <| starPre_append star1_34_4 <| starPre_append
    star1_34_h0 <| starPre_append star1_34_h1 <| starPre_append star1_34_h2 <| star1_34_h3) (by
    decide +kernel)
  · exact starPre_perm (star1_40_0) (by decide +kernel)
  · exact starPre_perm (star1_41_0) (by decide +kernel)
  · exact starPre_perm (starPre_append star1_42_0 <| star1_42_1) (by decide +kernel)
  · exact starPre_perm (starPre_append star1_43_0 <| starPre_append star1_43_1 <| starPre_append
    star1_43_2 <| starPre_append star1_43_3 <| starPre_append star1_43_4 <| starPre_append
    star1_43_h0 <| starPre_append star1_43_h1 <| starPre_append star1_43_h2 <| starPre_append
    star1_43_h3 <| star1_43_h4) (by decide +kernel)
  · exact starPre_perm (starPre_append star1_44_0 <| starPre_append star1_44_1 <| starPre_append
    star1_44_2 <| starPre_append star1_44_3 <| starPre_append star1_44_4 <| starPre_append
    star1_44_5 <| starPre_append star1_44_6 <| starPre_append star1_44_7 <| starPre_append
    star1_44_8 <| starPre_append star1_44_9 <| starPre_append star1_44_10 <| starPre_append
    star1_44_11 <| starPre_append star1_44_12 <| starPre_append star1_44_13 <| starPre_append
    star1_44_14 <| starPre_append star1_44_15 <| starPre_append star1_44_16 <| starPre_append
    star1_44_17 <| starPre_append star1_44_18 <| starPre_append star1_44_19 <| starPre_append
    star1_44_20 <| starPre_append star1_44_21 <| starPre_append star1_44_22 <| starPre_append
    star1_44_23 <| starPre_append star1_44_24 <| starPre_append star1_44_25 <| starPre_append
    star1_44_26 <| starPre_append star1_44_27 <| starPre_append star1_44_28 <| starPre_append
    star1_44_29 <| starPre_append star1_44_30 <| starPre_append star1_44_31 <| starPre_append
    star1_44_h0 <| starPre_append star1_44_h1 <| starPre_append star1_44_h2 <| starPre_append
    star1_44_h3 <| star1_44_h4) (by decide +kernel)

end AutoMath.RechtRe8.U
