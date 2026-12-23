# Step 30: `AutoMath/RechtRe8` (m = 8) in Lean

**Result: PASS.** `AutoMath.RechtRe8.target_proof : TargetProp` compiles and the full audit passes. Nothing was committed or pushed.

## What is proved
Complex Hermitian positive semidefinite `d x d` matrices, L2 operator norm, products of length 8:

| | holds | fails |
|---|---|---|
| inequality and lower bound | all n >= 14, d >= 1 | n = 8..13, every d >= n |
| upper bound | all n >= 11, d >= 1 | n = 8 (d >= 36), n = 9 (d >= 45), n = 10 (d >= 55) |

So, among n >= 8, n0^-(8) = 14, n0^+(8) = 11, and the two-sided threshold is 14 (`exact_thresholds`: equivalences for d >= 13, and for the upper bound d >= 55).

Not determined: the inequality and the lower bound for 8 <= n <= 13 with d < n; the upper bound for n = 8, 9, 10 with d below 36, 45, 55.

`hypotheses_nonvacuous` gives 14 pairwise non-commuting positive semidefinite 2 x 2 matrices.

## State of the staging tree
It was incomplete. `RechtReP0Core/Level.lean` and `Certificate.lean` did not exist although `LCert` and `UCert` import `Certificate`. `Patterns.lean` and `Perm.lean` did not compile. `Statement`, `Bounds`, `Positive`, `Witnesses` and `Solution` were missing. These are now written or fixed; the staging tree itself was not changed.

## Layout
- `AutoMath/RechtReP0Core/` (6 files and an aggregator): certificates on words without repeated letters.
- `AutoMath/RechtRe8/` (429 files): 6 hand-written or witness-assembly modules, `WitnessData`, and the generated `L*` and `U*` modules.
- Generators: `src/s30_m8_gen_lean.py`, `src/s30_m8_gen_witnesses.py`, `src/s30_m8_witness_data.py`.
- The 9 counterexamples are integer data; no `Rat`, no `native_decide`.

## Checks, all on the final files
| check | result |
|---|---|
| `lake build AutoMath` (includes `RechtRe8.Solution`) | 8078 jobs, exit 0, no warnings |
| `audit_lean.py --mode full --strict-lint` | passed: true, no errors, no lint warnings |
| axioms of the theorem and of `hypotheses_nonvacuous` | Classical.choice, Quot.sound, propext |
| `audit_lean.py --mode statement` | passed: true |
| `src/s30_check_modules.py` (435 modules, 1169 imports) | PASS: no forbidden token, blanket import, compiler message or unused import |
| `src/s30_replay.py` (separate kernel replay) | 23 modules accepted, 1 altered statement rejected as intended |

`Statement.lean` SHA256: `e58becff99f19927428abdc02f54750c686e3de1041b80869f1ce8f9ac592569`

## Limits of these checks
- The replay covers the hand-written and assembly modules (and `LConv0`, `UConv0`). The other generated `decide +kernel` modules were checked by the kernel during the build only, not replayed.
- The import check removes an import and recompiles in 21 cases. For the other imports it uses a name search (the module uses a name only that import defines, or it is the only import).
- In three cases (`LPos`, `UPos`, `P0Core/Patterns`) the script's trial failed on an unknown linter option, which says nothing about the import. They were repeated with `Mathlib.Tactic` supplied; all three imports are needed.
- An earlier run found one unused import (`RechtReL7Core.Gram` in `Perm.lean`). It was removed, then everything above was run again.
- The audit reported `articles_checked: []`: there is no m = 8 article in the audited location, so article hygiene was not tested.

## Files outside `RechtReP0Core/` and `RechtRe8/`
`AutoMath.lean` got three import lines, added after the first full audit passed. `workspace/dead_ends.md` got a Step 30 note. The 9 frozen modules have no changes in `git diff`.
