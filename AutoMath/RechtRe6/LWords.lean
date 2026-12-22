module

public import AutoMath.RechtRe6.LKernel

/-!
# The word identity
-/

@[expose] public section

namespace AutoMath.RechtRe6.L

open AutoMath.RechtReL7Core

theorem words0_0 :
    wordsAll t0 t1 3 6 Q R (((allRGS 0).drop (0 * 300)).take 300) = true := by
  decide +kernel

theorem words1_0 :
    wordsAll t0 t1 3 6 Q R (((allRGS 1).drop (0 * 300)).take 300) = true := by
  decide +kernel

theorem words2_0 :
    wordsAll t0 t1 3 6 Q R (((allRGS 2).drop (0 * 300)).take 300) = true := by
  decide +kernel

theorem words3_0 :
    wordsAll t0 t1 3 6 Q R (((allRGS 3).drop (0 * 300)).take 300) = true := by
  decide +kernel

theorem words4_0 :
    wordsAll t0 t1 3 6 Q R (((allRGS 4).drop (0 * 300)).take 300) = true := by
  decide +kernel

theorem words5_0 :
    wordsAll t0 t1 3 6 Q R (((allRGS 5).drop (0 * 300)).take 300) = true := by
  decide +kernel

theorem words6_0 :
    wordsAll t0 t1 3 6 Q R (((allRGS 6).drop (0 * 300)).take 300) = true := by
  decide +kernel

theorem words7_0 :
    wordsAll t0 t1 3 6 Q R (((allRGS 7).drop (0 * 300)).take 300) = true := by
  decide +kernel

theorem words7_1 :
    wordsAll t0 t1 3 6 Q R (((allRGS 7).drop (1 * 300)).take 300) = true := by
  decide +kernel

theorem words7_2 :
    wordsAll t0 t1 3 6 Q R (((allRGS 7).drop (2 * 300)).take 300) = true := by
  decide +kernel

end AutoMath.RechtRe6.L
