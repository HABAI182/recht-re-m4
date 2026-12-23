module

public import AutoMath.RechtRe8.LLevels
public import AutoMath.RechtRe8.LBlocks

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The tables with 1 marked letters agree with the matrices, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem conv1_0 : ∀ i < 15, convRow lev1_0 blks1_0 i = true := by
  decide +kernel

theorem size1_0 : lev1_0.size = true := by
  decide +kernel

theorem conv1_1 : ∀ i < 30, convRow lev1_1 blks1_1 i = true := by
  decide +kernel

theorem size1_1 : lev1_1.size = true := by
  decide +kernel

theorem conv1_2 : ∀ i < 25, convRow lev1_2 blks1_2 i = true := by
  decide +kernel

theorem size1_2 : lev1_2.size = true := by
  decide +kernel

theorem conv1_3 : ∀ i < 9, convRow lev1_3 blks1_3 i = true := by
  decide +kernel

theorem size1_3 : lev1_3.size = true := by
  decide +kernel

theorem conv1_4 : ∀ i < 1, convRow lev1_4 blks1_4 i = true := by
  decide +kernel

theorem size1_4 : lev1_4.size = true := by
  decide +kernel

end AutoMath.RechtRe8.L
