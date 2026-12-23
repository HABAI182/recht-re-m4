# Step 33: `AutoMath/UpperBoundFactor3` (general m, factor-3 bound) in Lean

**Result: PASS.** `AutoMath.UpperBoundFactor3.target_proof : TargetProp` compiles and the full audit passes. Nothing was committed or pushed.

## What is proved
Complex Hermitian positive semidefinite `d x d` matrices, L2 operator norm, products of length m, `W` the average over distinct indices, `P` the average.

1. For all `m >= 7`, `m <= n` with `n (1 - cos(2 pi/m)) < 3`, and all `d >= n(n-1)/2`: the upper bound `W <= ||P||^m` fails, and the inequality `||W|| <= ||P||^m` fails.
2. If `m >= 7`, `n >= m`, `d >= n(n-1)/2` and either of the two holds, then `3/(1 - cos(2 pi/m)) <= n` and `3 m^2/(2 pi^2) < n`.
3. If `m >= 7` and the upper bound holds for all `n >= N` with `n >= m` and all `d >= 1`, then `ceil(3/(1 - cos(2 pi/m))) <= N` and `3 m^2/(2 pi^2) < N`. This is the bound for `n_0^+(m)`.

These are the hypotheses and the dimension of the theorem on the upper side for general m in `paper/recht_re_unified.tex`. `m >= 7` loses nothing: for `2 <= m <= 6` no `n >= m` satisfies the condition (remark in the docstring, not a Lean theorem).

`hypotheses_nonvacuous`: for every `m >= 7` the pair `(m, m)` satisfies the hypotheses of part 1.

Not claimed: anything for `d < n(n-1)/2`; that a number `N` as in part 3 exists; that the bound is sharp (at m = 7 it is not); a separate statement over the reals (the matrices used have real entries, but `TargetProp` is about complex tuples).

## Proof, compared with the paper
Same family, shorter bookkeeping.
- `Family.lean`: matrices on `R^n + R^(n x n)`; `S` is the space of symmetric functions with zero diagonal and zero row sums. Positivity by the Schur complement and one Cauchy-Schwarz step. The invariant subspace `R^n + S` has dimension at most `n(n-1)/2`, by an injective map to functions on 2-element subsets. A product is applied one factor at a time, and only entries at unused indices are tracked, so no expansion in the vectors `w_lk` is needed.
- `Phase.lean`: the recursion is solved by `s_j = sin(j theta)/sin(theta)`, `c_j = 1 - kappa^2 t_j`; the sign of `t_m` is `sin(a + b) < sin a + sin b`. The angle is `min(arccos(1 - 3/n), 2 pi/(m - 1/2))`.
- `Transfer.lean`: compression to the invariant subspace gives every `d >= dim`.
- `Solution.lean`: assembly and the two consequences.

1052 lines in 5 files, no data files, no `decide`.

## Checks, on the final files
| check | result |
|---|---|
| `lake build AutoMath` with the two new imports | 8108 jobs, exit 0, no warnings |
| `audit_lean.py --mode full --strict-lint` | passed: true, no errors, no lint warnings |
| `audit_lean.py --mode statement` | passed: true |
| axioms of the theorem and of `hypotheses_nonvacuous` | Classical.choice, Quot.sound, propext |
| `src/s33_check_modules.py` (5 modules, 13 import trials) | PASS: no forbidden token, compiler message or unused import |
| separate kernel replay (`s33_replay.log`) | 5 modules accepted; altered `target_proof` rejected as intended |
| `src/s33_check_formulas.py` [numeric] | PSD, average 1 and `c_m > 1` at 7 pairs (m,n), agrees with the formula to 1e-14 |

`Statement.lean` SHA256: `d74f30418de67c57c726cecf9578b88692fa6c795408a84e58dc99baafcaa47d`

## Notes
- `audit_lean.py` only sees lines starting with `import` and only reads `Statement.lean` and `Solution.lean`; the three helper modules and the `public import` lines are covered by `src/s33_check_modules.py`.
- The import trial for `Phase.lean` replaces its only import by the lighter `Trigonometric.Basic`; it then fails at `Real.arccos`.
- The frozen Lean modules were not touched. The paper was not changed; it can now cite this theorem as formalized.
