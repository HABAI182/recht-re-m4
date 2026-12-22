# Step 15: Complete Zero-`sorry` Lean 4 Formalization & Full Audit of `AutoMath/RechtRe7` (`m = 7`, Exact Thresholds `n_0^-(7) = 11`, `n_0^+(7) = 9`, `n_0(7) = 11`)

You are working in `D:\AutoMath\recht_re4` with Lean 4 (`v4.36.0` + Mathlib `v4.36.0`), `AUTOMATH_LEAN_MEMORY_MB=4096`, and Python `D:\python\python.exe`.

**PRE-BUILT & PROVEN INFRASTRUCTURE READY TO USE**:
- `AutoMath/RechtReL7Core/` (all 13 modules) AND `AutoMath/RechtRe6/` (all 168 modules) are ALREADY compiled and audited cleanly (`audit_lean.py --mode full --strict-lint` PASSED with 0 warnings, 0 `sorry`, standard 3 axioms only!).
- `src/l7_gen_lean.py --m 7 --n0 native` ALREADY passed 100% dry-run (`L7 n0=11`: 64 coeff matrices, 1.2s; `U7 n0=9`: 98 coeff matrices, 3.6s)!
- Both Hostile Referee R1 (`73/73` math PASS) & R2 (`320/320` PASS, `GO` for `RechtRe7/Statement.lean`) have PASSED (`workspace/m7_referee_r2_report.md`!).

**STRICT ISOLATION & ZERO-TRUST RULES**:
1. **DO NOT** touch or modify ANY file inside `AutoMath/RechtRe4/`, `AutoMath/RechtRe5/`, `AutoMath/WeakVar77/`, or `AutoMath/RechtRe6/` (ALL FOUR are frozen and kernel-verified!).
2. **DO NOT** write any files to `C:`.
3. **ZERO SHORTCUTS**: NO `sorry`, NO `admit`, NO `axiom`, NO `native_decide`, NO `unsafe`, NO `implemented_by`. Standard 3 axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`). Zero warnings, zero unused imports (`audit_lean.py --mode full --strict-lint` MUST pass!).

---

## Step-by-Step Execution Plan (Clone the Proven `RechtRe6` Blueprint!)

### 1. Write & Freeze `AutoMath/RechtRe7/Statement.lean`
Model directly on `AutoMath/RechtRe6/Statement.lean` (same exact Mathlib `Matrix.Norms.L2Operator` complex-matrix definitions, `norm_eq_opNorm`, `card_injective`, `hypotheses_nonvacuous`, and Referee R2's exact conditions in `workspace/m7_referee_r2_report.md` §5!):
- Define `avgDistinct7 n d A`, `avgAll n d A`, `RechtRe7LowerHolds n d`, `RechtRe7UpperHolds n d`, and `RechtRe7Holds n d`.
- State `TargetProp : Prop` capturing ALL sharp one-sided and two-sided exact thresholds:
  1. Positive:
     - `∀ n d, 11 ≤ n → 1 ≤ d → RechtRe7Holds n d` (and `RechtRe7LowerHolds n d` for `n ≥ 11`)
     - `∀ n d, 9 ≤ n → 1 ≤ d → RechtRe7UpperHolds n d`
  2. Negative (lower side fails at `n = 7, 8, 9, 10`; upper side fails at `n = 7, 8`!):
     - Lower failures (using R2's square-root-free integer-scaled witnesses from `m7_referee_r2_report.md` §2 — all have `∑ A_j = n I` and 2D transfer recursion, ZERO `5040`-tuple enumeration!!):
       - `n = 7` (`d ≥ 7`, or `d ≥ 3` via octahedron+I upper -> wait: lower at `n = 7` has `β = 0, κ = 2/5, scale 35` giving `-23323/15625` in `d ≥ 7`, AND upper at `n = 7` has 3×3 spin-1 octahedron + `A_7 = I` giving `+81/80 * I_3` in `d ≥ 3`, so `¬ RechtRe7Holds 7 d` holds for ALL `d ≥ 3` AND `¬ RechtRe7LowerHolds 7 d` for `d ≥ 7` AND `¬ RechtRe7UpperHolds 7 d` for `d ≥ 3`!!)
       - `n = 8`: `¬ RechtRe7LowerHolds 8 d` (and `¬ RechtRe7Holds 8 d`) for `d ≥ 8` (`β = 0, κ = 4/11, scale 11`, `-2092327/1771561`) AND `¬ RechtRe7UpperHolds 8 d` for `d ≥ 9` (via `workspace/m7_witness_upper_n8.json` — verify cleanly in Lean! Check first if the `9×9` upper witness at `(7, 8)` is fast to prove in Lean without enumerating `40320` tuples — if it has clean symmetry/DP recursion, include `¬ RechtRe7UpperHolds 8 d` for `d ≥ 9`! If not, check if a simpler symmetric upper witness at `(7, 8)` exists or prove `workspace/m7_witness_upper_n8.json` via exact subset-DP / `decide +kernel`!).
       - `n = 9`: `¬ RechtRe7LowerHolds 9 d` (and `¬ RechtRe7Holds 9 d`) for `d ≥ 9` (`β = 1/25, κ = 2/5, scale 25`, `-283320747/244140625`).
       - `n = 10`: `¬ RechtRe7LowerHolds 10 d` (and `¬ RechtRe7Holds 10 d`) for `d ≥ 10` (`β = 2/35, κ = 2/5, scale 175`, `-271956717/262609375`, smaller scale than `1000`!!).
     - Hence exact equivalences corollary: for `n ≥ 7, d ≥ 10`, `RechtRe7Holds n d ↔ 11 ≤ n`, `RechtRe7LowerHolds n d ↔ 11 ≤ n`, and (with `(7, 8)` upper) `RechtRe7UpperHolds n d ↔ 9 ≤ n`!
- Run `audit_lean.py --mode statement` on `AutoMath/RechtRe7/Statement.lean` and freeze its SHA256 into `workspace/m7_statement_sha256.txt` BEFORE writing the proof!

### 2. Emit & Compile Certificate Modules (`AutoMath/RechtRe7/`)
- Run `D:\python\python.exe src\l7_gen_lean.py --m 7 --n0 native --jobs 4 --emit AutoMath\RechtRe7 --root AutoMath.RechtRe7` (using the exact same flag pattern that succeeded for `RechtRe6`!).
- Build cleanly with `AUTOMATH_LEAN_MEMORY_MB=4096 lake build ...` (keep `-j` conservative if needed so RAM stays `< 4 GB`).
- Write `AutoMath/RechtRe7/Positive.lean`, `AutoMath/RechtRe7/Counterexample.lean`, and `AutoMath/RechtRe7/Solution.lean`, and register `AutoMath.RechtRe7` in `AutoMath.lean` (WITHOUT touching `RechtRe4`, `RechtRe5`, `WeakVar77`, or `RechtRe6`!).

### 3. Full Zero-Trust Audit
- Run `D:\python\python.exe scripts\audit_lean.py --mode full --strict-lint --lean-root D:\AutoMath\recht_re4 --mod-name RechtRe7 --stmt-hash <SHA256> --out-json workspace\m7_audit_full.json` with `AUTOMATH_LEAN_MEMORY_MB=4096`!
- Verify `public import` hygiene across all `AutoMath/RechtRe7/*.lean` and verify `git status --short AutoMath\RechtRe4 AutoMath\RechtRe5 AutoMath\WeakVar77 AutoMath\RechtRe6` is empty!
- Write `workspace/step15_rechtre7_verdict.json`.
