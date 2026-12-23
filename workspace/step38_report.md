# Step 38: `AutoMath/WeakVarSmallBand` (failure for `k` above a fixed fraction of `n`) in Lean

**Result: PASS.** `AutoMath.WeakVarSmallBand.target_proof : TargetProp` compiles and the full strict audit passes. Nothing was committed or pushed.

## What is proved
Real symmetric positive semidefinite `d x d` matrices, L2 operator norm, `WeakVarHolds` from `WeakVarK2/Statement.lean` (unchanged). For `k <= n <= d`, `WeakVarHolds n k d` is false in each of these ranges:

| range | theorem in `Solution.lean` |
|---|---|
| `k >= 7`, `n <= 2k - 7` | `not_holds_half` |
| `n >= 33`, `5n <= 12k - 110` | `not_holds_slope` |
| `61 <= k <= 94`, `n <= (22k - 84)/9` | `not_holds_middle` |

`WeakVarAllK` can use the third range by importing `AutoMath.WeakVarSmallBand.Solution` and applying `not_holds_middle`.

`Statement.lean` writes the bounds without subtraction or division (`n + 7 <= 2k`, `5n + 110 <= 12k`, `9n + 84 <= 22k`). The forms with natural-number subtraction and floor division, as in the task text, were derived from the Lean theorems in `workspace/s38_scratch/Literal.lean`.

`hypotheses_nonvacuous`: for `k <= n` and `d >= 2` there are `n` pairwise noncommuting PSD matrices and injective `k`-tuples; each range contains a triple with `k < n`, namely `(k, n, d) = (8, 9, 9)`, `(24, 33, 33)`, `(61, 139, 139)`.

Not claimed: other `(k, n)`; `d < n`; the first inequality of the conjecture; complex matrices.

## Proof
- `Words`, `DeSaModel`: criterion for words of length `k`; simplex matrices. The average of the squares is the identity, and the value for distinct letters follows a three-term recursion `state`.
- `Invariant`: a quadratic form `q` with `q(alpha, C) < q(1, 0)` implying that the value exceeds 1.
- `Rows` (`7 <= n <= 220`): exact arithmetic in `Z[sqrt 2]` by one `decide +kernel`. For `n <= 22` all 72 needed pairs `(n, k)` are checked. For each of the 198 rows `n = 23..220` the smallest needed `k` is checked, and `mono_from` covers larger `k`. The rows `n = 125..220` give the third range. This is a different split from the 147 rows of the earlier Python check.
- `Analytic` (`n >= 221`): exponential bound.

## Changes to the staged draft
The draft compiled as it was, without warnings. Two edits: the redundant import `Mathlib.Analysis.Complex.Exponential` was removed from `Analytic.lean`, and a stray space in a docstring of `Statement.lean` was removed before the hash was taken. The staging copy was not changed.

## Checks, on the final files
| check | result |
|---|---|
| `lake build AutoMath.WeakVarSmallBand.Solution` | 5087 jobs, exit 0, no warnings |
| `audit_lean.py --mode full --strict-lint` | passed: true, no errors, no lint warnings |
| `lake build AutoMath` with the two new imports | 8238 jobs, exit 0, no warnings |
| axioms of the theorem and of `hypotheses_nonvacuous` | Classical.choice, Quot.sound, propext |
| forbidden tokens, all 7 modules | none |
| import trials, all 9 imports | every import is needed |
| separate kernel replay | 7 modules accepted; altered `target_proof` rejected as intended |
| hashes of the earlier Lean files | unchanged |

An import trial replaces an import by the imports of the imported module and expects a missing name. `src/s38_check.py` runs the last checks except the hashes; output in `workspace/s38_check.json`.

`Statement.lean` SHA256: `8f325e59e8ca2137baa1a1d85d463538c0c8b7f557af515a1ba90d9f753dae23`

`AutoMath.lean` was changed only after the full audit had passed on the final files. No `s37_*` file and no `WeakVarAllK` file was changed.
