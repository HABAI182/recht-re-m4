# Step 14: Complete Zero-`sorry` Lean 4 Formalization & Full Audit of `AutoMath/RechtRe6` (`m = 6`, Exact Thresholds `n_0^-(6) = 8`, `n_0^+(6) = 7`, `n_0(6) = 8`)

You are working in `D:\AutoMath\recht_re4` with Lean 4 (`v4.36.0` + Mathlib `v4.36.0`), `AUTOMATH_LEAN_MEMORY_MB=4096`, and Python `D:\python\python.exe`.

**PRE-BUILT & COMPILED INFRASTRUCTURE READY TO USE**:
- `AutoMath/RechtReL7Core/` (all 13 modules!) is ALREADY built and compiled cleanly with 0 `sorry` and 0 warnings (`lake build AutoMath.RechtReL7Core` passed!).
- `src/l7_gen_lean.py --m 6 --n0 native` ALREADY passed 100% dry-run (`L6 n0=8`: 55 coeff matrices, 1.0s; `U6 n0=7`: 81 coeff matrices, 3.8s)!

**STRICT ISOLATION & ZERO-TRUST RULES**:
1. **DO NOT** touch or modify ANY file inside `AutoMath/RechtRe4/`, `AutoMath/RechtRe5/`, or `AutoMath/WeakVar77/`! (You MAY add minor clean helper lemmas to `AutoMath/RechtReL7Core/` ONLY if strictly needed by emitted modules, keeping `RechtReL7Core` 0-`sorry` and 0-warning.)
2. **DO NOT** write any files to `C:`.
3. **ZERO SHORTCUTS**: NO `sorry`, NO `admit`, NO `axiom`, NO `native_decide`, NO `unsafe`, NO `implemented_by`. Standard 3 axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`). Zero warnings, zero unused imports (`audit_lean.py --mode full --strict-lint` MUST pass!).

---

## Step-by-Step Execution Plan

### 1. Write & Freeze `AutoMath/RechtRe6/Statement.lean`
Inspect `AutoMath/RechtRe5/Statement.lean` and `AutoMath/RechtReL7Core/Defs.lean` + `Norm.lean` + `Certificate.lean` so `Statement.lean` matches the exact Mathlib `Matrix.Norms.L2Operator` complex-matrix style and Referee R2's exact conditions (`workspace/m6_referee_r2_report.md` §5):
- Define `avgDistinct6 n d (A : Fin n → Matrix (Fin d) (Fin d) ℂ)` (`((Nat.descFactorial n 6 : ℝ)⁻¹) • ∑ t with Function.Injective t, ∏ ...`) and `avgAll n d A` (`((n : ℝ)⁻¹) • ∑ i, A i`), `RechtRe6Holds n d : Prop := ∀ A, (∀ i, (A i).PosSemidef) → ‖avgDistinct6 n d A‖ ≤ ‖avgAll n d A‖ ^ 6`, plus sharp one-sided predicates `RechtRe6LowerHolds n d` (`-(‖avgAll‖^6 • 1) ⪯ avgDistinct6`) and `RechtRe6UpperHolds n d` (`avgDistinct6 ⪯ ‖avgAll‖^6 • 1`) (using `PosSemidef` of `‖avgAll‖^6 • 1 + avgDistinct6` and `‖avgAll‖^6 • 1 - avgDistinct6`!).
- State `TargetProp : Prop` cleanly capturing ALL sharp results:
  1. `(∀ n d, 8 ≤ n → 1 ≤ d → RechtRe6Holds n d)` (and equivalently `RechtRe6LowerHolds n d` for `n ≥ 8`, `RechtRe6UpperHolds n d` for `n ≥ 7`!)
  2. `(∀ d, 2 ≤ d → ¬ RechtRe6Holds 6 d)` (via 2×2 Bloch octahedron `-16/15 * I_2`!)
  3. `(∀ d, 3 ≤ d → ¬ RechtRe6UpperHolds 6 d)` (via 3×3 spin-1 octahedron `+81/80 * I_3`!)
  4. `(∀ d, 7 ≤ d → ¬ RechtRe6Holds 7 d)` (via 7×7 rational De Sa `q = 2/5`, `-15939/15625`!)
  (Hence for `n ≥ 6, d ≥ 7`, `RechtRe6Holds n d ↔ 8 ≤ n` as a direct corollary!)
- Include `norm_eq_opNorm`, `card_injective`, and `hypotheses_nonvacuous` (just like `RechtRe5/Statement.lean` and `WeakVar77/Statement.lean`!).
- Verify `Statement.lean` compiles cleanly with 0 warnings, run `audit_lean.py --mode statement`, and freeze its SHA256 into `workspace/m6_statement_sha256.txt`! NEVER modify `Statement.lean` after freezing!

### 2. Emit & Compile the Uniform Certificate Modules (`AutoMath/RechtRe6/`)
- Run `D:\python\python.exe src\l7_gen_lean.py --m 6 --n0 native --jobs 4 --emit AutoMath\RechtRe6 --root AutoMath.RechtRe6` (check exact `--features` / `--emit` flags inside `src/l7_gen_lean.py` first!).
- Wire the emitted modules cleanly into `AutoMath/RechtRe6/Positive.lean` (proving `RechtRe6LowerHolds n d` for all `n ≥ 8`, `RechtRe6UpperHolds n d` for all `n ≥ 7`, and `RechtRe6Holds n d` for all `n ≥ 8, d ≥ 1` via `AutoMath.RechtReL7Core`!).
- Build each generated certificate module cleanly (`AUTOMATH_LEAN_MEMORY_MB=4096 lake build ...`, watch memory stays under 4 GB; use `-j 2` or `-j 1` if needed so parallel `decide +kernel` jobs don't spike RAM!).

### 3. Prove `AutoMath/RechtRe6/Counterexample.lean` & `AutoMath/RechtRe6/Solution.lean`
- **`(6, 6)` lower (`d ≥ 2`)**: 2×2 Bloch octahedron Gaussian-integer matrices (`W = -(16/15) I_2`, zero-padded to all `d ≥ 2`, proved by `decide +kernel` on the 720 permutations or direct exact sum — no `sorry`!).
- **`(6, 6)` upper (`d ≥ 3`)**: 3×3 spin-1 octahedron Gaussian-integer matrices (`W = +(81/80) I_3`, zero-padded to all `d ≥ 3`!).
- **`(6, 7)` lower (`d ≥ 7`)**: 7×7 rational De Sa `q = 2/5` (`35 A_j = 35 I + 14(1 e_jᵀ + e_j 1ᵀ) - 4 J`, `W 1 = -(15939/15625) 1`, proved via the exact 2D transfer-matrix induction on used indices — ZERO `5040`-tuple enumeration in Lean!! Zero-padded to all `d ≥ 7`!).
- Assemble `AutoMath/RechtRe6/Solution.lean` proving `TargetProp` cleanly, and add `AutoMath.RechtRe6` to `AutoMath.lean` (WITHOUT modifying `RechtRe4`, `RechtRe5`, or `WeakVar77`!).

### 4. Full Zero-Trust Audit
- Run `D:\python\python.exe scripts\audit_lean.py --mode full --strict-lint --lean-root D:\AutoMath\recht_re4 --mod-name RechtRe6 --stmt-hash <SHA256> --out-json workspace\m6_audit_full.json` with `AUTOMATH_LEAN_MEMORY_MB=4096`!
- Also verify `public import` hygiene by hand on all `AutoMath/RechtRe6/*.lean` files and verify `git status --short AutoMath\RechtRe4 AutoMath\RechtRe5 AutoMath\WeakVar77` is empty!
- Write `workspace/step14_rechtre6_verdict.json` with build times, module list, axioms, and SHA256 hashes.
