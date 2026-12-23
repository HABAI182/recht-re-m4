module

public import AutoMath.RechtReP0Core.Patterns
public import AutoMath.RechtRe8.UWordsP0
public import AutoMath.RechtRe8.UWordsP1
public import AutoMath.RechtRe8.UWordsP2
public import AutoMath.RechtRe8.UWordsP3
public import AutoMath.RechtRe8.UWordsP4
public import AutoMath.RechtRe8.UWordsP5
public import AutoMath.RechtRe8.UWordsP6
public import AutoMath.RechtRe8.UWordsP7
public import AutoMath.RechtRe8.UWordsP8
public import AutoMath.RechtRe8.UWordsP9
public import AutoMath.RechtRe8.UWordsP10
public import AutoMath.RechtRe8.UWordsP11
public import AutoMath.RechtRe8.UWordsP12
public import AutoMath.RechtRe8.UWordsP13
public import AutoMath.RechtRe8.UWordsP14
public import AutoMath.RechtRe8.UWordsP15
public import AutoMath.RechtRe8.UWordsP16
public import AutoMath.RechtRe8.UWordsP17
public import AutoMath.RechtRe8.UWordsP18
public import AutoMath.RechtRe8.UWordsP19
public import AutoMath.RechtRe8.UWordsP20
public import AutoMath.RechtRe8.UWordsP21
public import AutoMath.RechtRe8.UWordsP22

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The word identity, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem words : WordsOk t0 t1 4 8 Q R := by
  intro l hl
  interval_cases l
  · exact words_of_prefix 0 0 (words0_0) (by decide +kernel)
  · exact words_of_prefix 0 1 (words1_0) (by decide +kernel)
  · exact words_of_prefix 0 2 (words2_0) (by decide +kernel)
  · exact words_of_prefix 0 3 (words3_0) (by decide +kernel)
  · exact words_of_prefix 0 4 (words4_0) (by decide +kernel)
  · exact words_of_prefix 0 5 (words5_0) (by decide +kernel)
  · exact words_of_prefix 2 4 (words6_0) (by decide +kernel)
  · exact words_of_prefix 3 4 (wordsPre_append words7_0 <| wordsPre_append words7_1 <|
    wordsPre_append words7_2 <| words7_3) (by decide +kernel)
  · exact words_of_prefix 4 4 (wordsPre_append words8_0 <| wordsPre_append words8_1 <|
    wordsPre_append words8_2 <| wordsPre_append words8_3 <| wordsPre_append words8_4 <|
    wordsPre_append words8_5 <| wordsPre_append words8_6 <| wordsPre_append words8_7 <|
    wordsPre_append words8_8 <| wordsPre_append words8_9 <| wordsPre_append words8_10 <|
    wordsPre_append words8_11 <| wordsPre_append words8_12 <| words8_13) (by decide +kernel)
  · exact words_of_prefix 5 4 (wordsPre_append words9_0 <| wordsPre_append words9_1 <|
    wordsPre_append words9_2 <| wordsPre_append words9_3 <| wordsPre_append words9_4 <|
    wordsPre_append words9_5 <| wordsPre_append words9_6 <| wordsPre_append words9_7 <|
    wordsPre_append words9_8 <| wordsPre_append words9_9 <| wordsPre_append words9_10 <|
    wordsPre_append words9_11 <| wordsPre_append words9_12 <| wordsPre_append words9_13 <|
    wordsPre_append words9_14 <| wordsPre_append words9_15 <| wordsPre_append words9_16 <|
    wordsPre_append words9_17 <| wordsPre_append words9_18 <| wordsPre_append words9_19 <|
    wordsPre_append words9_20 <| wordsPre_append words9_21 <| wordsPre_append words9_22 <|
    wordsPre_append words9_23 <| wordsPre_append words9_24 <| wordsPre_append words9_25 <|
    wordsPre_append words9_26 <| wordsPre_append words9_27 <| wordsPre_append words9_28 <|
    wordsPre_append words9_29 <| wordsPre_append words9_30 <| wordsPre_append words9_31 <|
    wordsPre_append words9_32 <| wordsPre_append words9_33 <| wordsPre_append words9_34 <|
    wordsPre_append words9_35 <| wordsPre_append words9_36 <| wordsPre_append words9_37 <|
    wordsPre_append words9_38 <| wordsPre_append words9_39 <| wordsPre_append words9_40 <|
    wordsPre_append words9_41 <| wordsPre_append words9_42 <| wordsPre_append words9_43 <|
    wordsPre_append words9_44 <| wordsPre_append words9_45 <| wordsPre_append words9_46 <|
    wordsPre_append words9_47 <| wordsPre_append words9_48 <| wordsPre_append words9_49 <|
    words9_50) (by decide +kernel)

end AutoMath.RechtRe8.U
