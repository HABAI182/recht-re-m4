module

public import AutoMath.RechtRe8.LLevels
public import AutoMath.RechtRe8.LBlocks

-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The tables with 0 marked letters agree with the matrices, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem conv0_0 : ∀ i < 5, convRow lev0_0 blks0_0 i = true := by
  decide +kernel

theorem size0_0 : lev0_0.size = true := by
  decide +kernel

theorem conv0_1 : ∀ i < 10, convRow lev0_1 blks0_1 i = true := by
  decide +kernel

theorem size0_1 : lev0_1.size = true := by
  decide +kernel

theorem conv0_2 : ∀ i < 10, convRow lev0_2 blks0_2 i = true := by
  decide +kernel

theorem size0_2 : lev0_2.size = true := by
  decide +kernel

theorem conv0_3 : ∀ i < 5, convRow lev0_3 blks0_3 i = true := by
  decide +kernel

theorem size0_3 : lev0_3.size = true := by
  decide +kernel

theorem conv0_4 : ∀ i < 1, convRow lev0_4 blks0_4 i = true := by
  decide +kernel

theorem size0_4 : lev0_4.size = true := by
  decide +kernel

end AutoMath.RechtRe8.L
