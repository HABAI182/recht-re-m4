module

public import AutoMath.RechtReP0Core.Certificate
public import AutoMath.RechtRe8.UConv0
public import AutoMath.RechtRe8.UConv1
public import AutoMath.RechtRe8.UFrame0
public import AutoMath.RechtRe8.UFrame1
public import AutoMath.RechtRe8.UWords
public import AutoMath.RechtRe8.UPos

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The certificate, side U
-/

@[expose] public section

namespace AutoMath.RechtRe8.U

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

theorem good0_0 : LevOk 0 11 lev0_0 blks0_0 where
  slots := slots0_0_ok
  size := size0_0
  conv := conv0_0
  shapes := by
    simp only [blks0_0, List.forall_mem_cons]
    exact ⟨⟨rfl, shape0_ok⟩, by simp⟩
  fams := by decide +kernel
  pos := by
    simp only [blks0_0, List.forall_mem_cons]
    exact ⟨pos0_0, by simp⟩

theorem good0_1 : LevOk 0 11 lev0_1 blks0_1 where
  slots := slots0_1_ok
  size := size0_1
  conv := conv0_1
  shapes := by
    simp only [blks0_1, List.forall_mem_cons]
    exact ⟨⟨rfl, shape1_ok⟩, by simp⟩
  fams := by decide +kernel
  pos := by
    simp only [blks0_1, List.forall_mem_cons]
    exact ⟨pos0_1, by simp⟩

theorem good0_2 : LevOk 0 11 lev0_2 blks0_2 where
  slots := slots0_2_ok
  size := size0_2
  conv := conv0_2
  shapes := by
    simp only [blks0_2, List.forall_mem_cons]
    exact ⟨⟨rfl, shape2_ok⟩, ⟨rfl, shape11_ok⟩, by simp⟩
  fams := by decide +kernel
  pos := by
    simp only [blks0_2, List.forall_mem_cons]
    exact ⟨pos0_2, pos0_11, by simp⟩

theorem good0_3 : LevOk 0 11 lev0_3 blks0_3 where
  slots := slots0_3_ok
  size := size0_3
  conv := conv0_3
  shapes := by
    simp only [blks0_3, List.forall_mem_cons]
    exact ⟨⟨rfl, shape3_ok⟩, ⟨rfl, shape21_ok⟩, ⟨rfl, shape111_ok⟩, by simp⟩
  fams := by decide +kernel
  pos := by
    simp only [blks0_3, List.forall_mem_cons]
    exact ⟨pos0_3, pos0_21, pos0_111, by simp⟩

theorem good0_4 : LevOk 0 11 lev0_4 blks0_4 where
  slots := slots0_4_ok
  size := size0_4
  conv := conv0_4
  shapes := by
    simp only [blks0_4, List.forall_mem_cons]
    exact ⟨⟨rfl, shape4_ok⟩, ⟨rfl, shape31_ok⟩, ⟨rfl, shape22_ok⟩, ⟨rfl, shape211_ok⟩, ⟨rfl,
      shape1111_ok⟩, by simp⟩
  fams := by decide +kernel
  pos := by
    simp only [blks0_4, List.forall_mem_cons]
    exact ⟨pos0_4, pos0_31, pos0_22, pos0_211, pos0_1111, by simp⟩

theorem good1_0 : LevOk 1 11 lev1_0 blks1_0 where
  slots := slots1_0_ok
  size := size1_0
  conv := conv1_0
  shapes := by
    simp only [blks1_0, List.forall_mem_cons]
    exact ⟨⟨rfl, shape0_ok⟩, by simp⟩
  fams := by decide +kernel
  pos := by
    simp only [blks1_0, List.forall_mem_cons]
    exact ⟨pos1_0, by simp⟩

theorem good1_1 : LevOk 1 11 lev1_1 blks1_1 where
  slots := slots1_1_ok
  size := size1_1
  conv := conv1_1
  shapes := by
    simp only [blks1_1, List.forall_mem_cons]
    exact ⟨⟨rfl, shape1_ok⟩, by simp⟩
  fams := by decide +kernel
  pos := by
    simp only [blks1_1, List.forall_mem_cons]
    exact ⟨pos1_1, by simp⟩

theorem good1_2 : LevOk 1 11 lev1_2 blks1_2 where
  slots := slots1_2_ok
  size := size1_2
  conv := conv1_2
  shapes := by
    simp only [blks1_2, List.forall_mem_cons]
    exact ⟨⟨rfl, shape2_ok⟩, ⟨rfl, shape11_ok⟩, by simp⟩
  fams := by decide +kernel
  pos := by
    simp only [blks1_2, List.forall_mem_cons]
    exact ⟨pos1_2, pos1_11, by simp⟩

theorem good1_3 : LevOk 1 11 lev1_3 blks1_3 where
  slots := slots1_3_ok
  size := size1_3
  conv := conv1_3
  shapes := by
    simp only [blks1_3, List.forall_mem_cons]
    exact ⟨⟨rfl, shape3_ok⟩, ⟨rfl, shape21_ok⟩, ⟨rfl, shape111_ok⟩, by simp⟩
  fams := by decide +kernel
  pos := by
    simp only [blks1_3, List.forall_mem_cons]
    exact ⟨pos1_3, pos1_21, pos1_111, by simp⟩

theorem good1_4 : LevOk 1 11 lev1_4 blks1_4 where
  slots := slots1_4_ok
  size := size1_4
  conv := conv1_4
  shapes := by
    simp only [blks1_4, List.forall_mem_cons]
    exact ⟨⟨rfl, shape4_ok⟩, ⟨rfl, shape31_ok⟩, ⟨rfl, shape22_ok⟩, ⟨rfl, shape211_ok⟩, ⟨rfl,
      shape1111_ok⟩, by simp⟩
  fams := by decide +kernel
  pos := by
    simp only [blks1_4, List.forall_mem_cons]
    exact ⟨pos1_4, pos1_31, pos1_22, pos1_211, pos1_1111, by simp⟩

/-- The certificate of side U. -/
theorem cert : P0Cert 8 11 4 (-1) t0 t1 Q R D0 D1 levs0 levs1 where
  words := words
  star₀ := star0
  star₁ := star1
  posQ := by decide +kernel
  posD₀ := by decide +kernel
  posD₁ := by decide +kernel
  ratio := by decide +kernel
  levs₀ := by
    simp only [levs0, List.forall_mem_cons]
    exact ⟨⟨_, good0_0⟩, ⟨_, good0_1⟩, ⟨_, good0_2⟩, ⟨_, good0_3⟩, ⟨_, good0_4⟩, by simp⟩
  levs₁ := by
    simp only [levs1, List.forall_mem_cons]
    exact ⟨⟨_, good1_0⟩, ⟨_, good1_1⟩, ⟨_, good1_2⟩, ⟨_, good1_3⟩, ⟨_, good1_4⟩, by simp⟩

end AutoMath.RechtRe8.U
