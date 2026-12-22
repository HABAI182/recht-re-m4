module

public import AutoMath.WeakVarK2Sharp.PairPoly

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Data of the model on ordered pairs for `n = 39, …, 51`

For each `n` the data consist of the eleven coefficients of the matrices, the bound `μ` and the
vector `(f; r, r, r)`. All inequalities are checked by evaluation over `ℤ`.
-/

@[expose] public section

namespace AutoMath.WeakVarK2Sharp

/-- The data for `n = 39`. -/
def par39 : Par ℤ :=
  ⟨39, 10000000, 31809, 31572, 1306, 17205600, 1, -855317, 280471, -1090152, -1014044, 83007⟩

theorem good39 : Good par39 (15248391 * 10 ^ 52) 2217914 (-105) := by
  decide +kernel

/-- The data for `n = 40`. -/
def par40 : Par ℤ :=
  ⟨40, 1000000, 5552, 4982, 224, -1730802, 0, 12220, 34355, 109987, 94157, -2670⟩

theorem good40 : Good par40 (1611607 * 10 ^ 45) 3457535 (-269) := by
  decide +kernel

/-- The data for `n = 41`. -/
def par41 : Par ℤ :=
  ⟨41, 1000000, 5469, 4908, 227, -1739925, 0, 11931, 33561, 108355, 92519, -2559⟩

theorem good41 : Good par41 (1693253 * 10 ^ 45) 7210633 (-539) := by
  decide +kernel

/-- The data for `n = 42`. -/
def par42 : Par ℤ :=
  ⟨42, 1000000, 6023, 6175, 273, -1749579, 0, 9520, 30582, 103474, 97996, -2438⟩

theorem good42 : Good par42 (178235 * 10 ^ 46) 4344939 (-368) := by
  decide +kernel

/-- The data for `n = 43`. -/
def par43 : Par ℤ :=
  ⟨43, 1000000, 6106, 5920, 275, -1758415, 0, 10171, 30846, 103462, 93538, -2351⟩

theorem good43 : Good par43 (186832 * 10 ^ 46) 4661767 (-392) := by
  decide +kernel

/-- The data for `n = 44`. -/
def par44 : Par ℤ :=
  ⟨44, 1000000, 6026, 5833, 277, -1767038, 0, 9975, 30212, 102071, 91973, -2260⟩

theorem good44 : Good par44 (195632 * 10 ^ 46) 9375472 (-761) := by
  decide +kernel

/-- The data for `n = 45`. -/
def par45 : Par ℤ :=
  ⟨45, 1000000, 6188, 5491, 279, -1775501, 0, 11097, 30939, 102718, 86134, -2181⟩

theorem good45 : Good par45 (204635 * 10 ^ 46) 5807662 (-457) := by
  decide +kernel

/-- The data for `n = 46`. -/
def par46 : Par ℤ :=
  ⟨46, 1000000, 6450, 4999, 282, 1783801, 0, -70927, 28777, -104043, -77982, 5992⟩

theorem good46 : Good par46 (21384 * 10 ^ 47) 6669875 (-504) := by
  decide +kernel

/-- The data for `n = 47`. -/
def par47 : Par ℤ :=
  ⟨47, 1000000, 5435, 4022, 238, -1791089, -1, 13431, 32196, 103437, 74489, -2017⟩

theorem good47 : Good par47 (222552 * 10 ^ 46) 5174836 (-321) := by
  decide +kernel

/-- The data for `n = 48`. -/
def par48 : Par ℤ :=
  ⟨48, 100000, 547, 383, 24, -179910, 0, 1400, 3225, 10296, 7077, -194⟩

theorem good48 : Good par48 (232133 * 10 ^ 38) 8944017 (-523) := by
  decide +kernel

/-- The data for `n = 49`. -/
def par49 : Par ℤ :=
  ⟨49, 1000000, 5405, 3775, 240, -1807117, 1, 13785, 31695, 101756, 69585, -1870⟩

theorem good49 : Good par49 (241912 * 10 ^ 46) 1744265 (-101) := by
  decide +kernel

/-- The data for `n = 50`. -/
def par50 : Par ℤ :=
  ⟨50, 500000000, 96864, 57167, -10624, 891069800, 15804600, -4904300, -15804600, 49352100,
    -4904300, 0⟩

theorem good50 : Good par50 (97657123 * 10 ^ 65) 5000000 3 := by
  decide +kernel

/-- The data for `n = 51`. -/
def par51 : Par ℤ :=
  ⟨51, 1000000000, 179224, 105218, -19447, 1787886500, 31119200, -9719500, -31119200, 97576000,
    -9719500, 0⟩

theorem good51 : Good par51 (260102033 * 10 ^ 67) 2000000 1 := by
  decide +kernel

end AutoMath.WeakVarK2Sharp
