module

public import AutoMath.RechtReP0Core.Weights
public import AutoMath.RechtRe8.LX0C0
public import AutoMath.RechtRe8.LX0C1
public import AutoMath.RechtRe8.LX0C2
public import AutoMath.RechtRe8.LX0C3
public import AutoMath.RechtRe8.LX0C4
public import AutoMath.RechtRe8.LX1C0
public import AutoMath.RechtRe8.LX1C1
public import AutoMath.RechtRe8.LX1C2
public import AutoMath.RechtRe8.LX1C3
public import AutoMath.RechtRe8.LX1C4

/-!
# The levels, side L
-/

@[expose] public section

namespace AutoMath.RechtRe8.L

open AutoMath.RechtReL7Core
open AutoMath.RechtReP0Core

/-- Polynomial `Q`. -/
noncomputable def Q : ZPoly := [3967580897280, 3180263374848, 1106747195392, 218436599808,
  26746847232, 2080899072, 100466688, 2752512, 32768]

/-- Polynomial `R`. -/
noncomputable def R : ZPoly := [48358655787008, 27633517592576, 6908379398144, 986911342592,
  88117084160, 5035261952, 179830784, 3670016, 32768]

/-- Polynomial `D0`. -/
noncomputable def D0 : ZPoly := [278970531840, 168814485504, 43590684672, 6226642944, 531440640,
  27104256, 764928, 9216]

/-- Polynomial `D1`. -/
noncomputable def D1 : ZPoly := [68319313920, 51508887552, 16449785856, 2887041024, 300948480,
  18643968, 635904, 9216]

/-- The level with 0 marked letters and 0 pairs. -/
noncomputable def lev0_0 : Lev := ⟨0, slots0_0, perms0, [200858782924800, 203404354191360,
  92249905840128, 24675611664384, 4311145598976, 514073032704, 42370836480, 2383589376, 87588864,
  1898496, 18432], X0_0⟩

/-- The level with 0 marked letters and 1 pairs. -/
noncomputable def lev0_1 : Lev := ⟨1, slots0_1, perms1, [9325586350080, 8562454437888,
  3475014801408, 818240136192, 123196243968, 12300696576, 814528512, 34495488, 847872, 9216],
  X0_1⟩

/-- The level with 0 marked letters and 2 pairs. -/
noncomputable def lev0_2 : Lev := ⟨2, slots0_2, perms2, [5806080, 2780928, 496512, 39168, 1152],
  X0_2⟩

/-- The level with 0 marked letters and 3 pairs. -/
noncomputable def lev0_3 : Lev := ⟨3, slots0_3, perms3, [448, 64], X0_3⟩

/-- The level with 0 marked letters and 4 pairs. -/
noncomputable def lev0_4 : Lev := ⟨4, slots0_4, perms4, [2162160, 1153956, 255424, 30015, 1975,
  69, 1], X0_4⟩

/-- All levels with 0 marked letters. -/
noncomputable def levs0 : List Lev := [lev0_0, lev0_1, lev0_2, lev0_3, lev0_4]

/-- The level with 1 marked letters and 0 pairs. -/
noncomputable def lev1_0 : Lev := ⟨0, slots1_0, perms0, [20065812480, 17692950528, 6655315968,
  1384648704, 172108800, 12782592, 525312, 9216], X1_0⟩

/-- The level with 1 marked letters and 1 pairs. -/
noncomputable def lev1_1 : Lev := ⟨1, slots1_1, perms1, [1337720832, 1008599040, 314191872,
  51747840, 4750848, 230400, 4608], X1_1⟩

/-- The level with 1 marked letters and 2 pairs. -/
noncomputable def lev1_2 : Lev := ⟨2, slots1_2, perms2, [193536, 84096, 12096, 576], X1_2⟩

/-- The level with 1 marked letters and 3 pairs. -/
noncomputable def lev1_3 : Lev := ⟨3, slots1_3, perms3, [192, 32], X1_3⟩

/-- The level with 1 marked letters and 4 pairs. -/
noncomputable def lev1_4 : Lev := ⟨4, slots1_4, perms4, [1235520, 725592, 176554, 22785, 1645, 63,
  1], X1_4⟩

/-- All levels with 1 marked letters. -/
noncomputable def levs1 : List Lev := [lev1_0, lev1_1, lev1_2, lev1_3, lev1_4]

end AutoMath.RechtRe8.L
