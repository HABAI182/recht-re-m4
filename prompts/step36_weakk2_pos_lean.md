# Step 36: Build & Full-Audit `AutoMath/WeakVarK2Pos` (Complete Lean 4 Iff Classification of `weak-variance-conj` at `k = 2`: Holds Iff `n <= 38`)

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\recht_re4`.
- **PARALLEL SAFETY (CRITICAL)**: A sibling worker (`step37`) is running pure-Python/staging codegen for `WeakVarSmallBand`/`WeakVarAllK` simultaneously (`src/s37_*`, `workspace/s37_*`).
  - You are the **SOLE owner** of `lake build`, `AutoMath/WeakVarK2Pos/`, `src/s36_k2pos_*`, `workspace/s36_*`, `workspace/step36_*`.
  - **DO NOT touch** any of the 11 frozen Lean modules (`RechtRe4`, `RechtRe5`, `RechtRe5Upper`, `RechtReL7Core`, `RechtRe6`, `RechtRe7`, `RechtReP0Core`, `RechtRe8`, `UpperBoundFactor3`, `WeakVar77`, `WeakVarK2`, `WeakVarK2Sharp`).
  - **DO NOT touch** `src/s37_*`, `workspace/s37_*`, `src/s36_duet_chanC_verify.py`.
  - Update `AutoMath.lean` ONLY AFTER `audit_lean.py --mode full --strict-lint` passes!

## Existing Verified Assets (Ready to Drop Straight Into Lean 4!)
1. **Two tiny, 100%-verified pure-`Int` diagonally-dominant certificates covering ALL `2 <= n <= 38`**:
   - `workspace/s31_k2_pos_uniform_2_37.json` (25 KB): ONE uniform-in-`n` pure-`Int` SDD certificate (10 families, 49 matrices, max block size `14`, Lemma K cut `c(n) = (202 + n) / 127`) covering EVERY `n = 2..37` (279 word patterns of length `<= 6`, ZERO residual!).
   - `workspace/s31_k2_pos_point_38.json` (29 KB): ONE pure-`Int` SDD certificate (18 families, 18 matrices, max block size `27`, Lemma K cut `c = 15505 / 8192`) covering `n = 38` (5,296 word patterns of length `<= 8`, ZERO residual!).
   - Independent zero-import verifier: `src/s31_k2_pos_verify.py` (PASSED in 4 seconds!).
2. **Already Kernel-Verified Lean 4 Building Blocks (IMPORT DIRECTLY!)**:
   - `AutoMath/WeakVarK2/Statement.lean` (`WeakVarHolds n 2 d`)
   - `AutoMath/WeakVarK2Sharp/Statement.lean` & `Solution.lean` (`∀ n d, 39 ≤ n → 1 + n * (n - 1) ≤ d → ¬ WeakVarHolds n 2 d`)
   - `AutoMath/WeakVarK2Sharp/LemmaK.lean` (`lemmaK` and `lemmaK_cut`: if `‖T‖ ≤ μ ^ 2`, `1 ≤ 2 c ^ 2`, `n ≤ (2 c ^ 2 - 1) ^ 2`, then `‖P‖ ≤ c * μ`!)
   - `AutoMath/RechtReL7Core/SDD.lean` (pure-`Int` diagonally-dominant PSD engine, zero `Rat`, zero `native_decide`!).

## Target Theorem (`AutoMath/WeakVarK2Pos/Statement.lean`)
```lean
def TargetProp : Prop :=
  (∀ n d : ℕ, 2 ≤ n → n ≤ 38 → 1 ≤ d → WeakVarHolds n 2 d) ∧
    (∀ n d : ℕ, 2 ≤ n → 1 + n * (n - 1) ≤ d → (WeakVarHolds n 2 d ↔ n ≤ 38))
```
(Also include `hypotheses_nonvacuous` matching `WeakVarK2/Statement.lean` and `WeakVarK2Sharp/Statement.lean`! Note the second conjunct combines the new positive theorem `2 <= n <= 38` with `AutoMath.WeakVarK2Sharp.target_proof` for `n >= 39`, delivering the **100% Lean 4 verified complete if-and-only-if classification of `weak-variance-conj` at `k = 2`**!)

## Engineering Rules
- Reuse `AutoMath.WeakVarK2Sharp.lemmaK_cut` directly for both `c(n) = (202 + n) / 127` (`2 <= n <= 37`) and `c = 15505 / 8192` (`n = 38`).
- Pure `Int` + `decide +kernel` (ZERO `Rat`, ZERO `native_decide`, ZERO `sorry`, ZERO warnings, clean minimal imports).
- Split generated certificate data into clean, fast-compiling modules (like `RechtRe7` / `RechtRe8`) so `lake build` finishes fast with `$env:AUTOMATH_LEAN_MEMORY_MB='4096'`.

## Verification & Audit Requirements
1. Build with `$env:AUTOMATH_LEAN_MEMORY_MB='4096'; lake build AutoMath.WeakVarK2Pos.Solution`.
2. Compute SHA256 of `AutoMath/WeakVarK2Pos/Statement.lean` and save to `workspace/s36_weakvark2pos_sha256.txt`.
3. Run `D:\python\python.exe scripts\audit_lean.py --mode full --lean-root D:\AutoMath\recht_re4 --mod-name WeakVarK2Pos --stmt-hash <SHA> --strict-lint --out-json workspace/s36_weakvark2pos_audit.json`.
4. Verify `passed: true`, 0 `sorry`, 0 `native_decide`, 0 lint warnings, ONLY `{Classical.choice, Quot.sound, propext}`, clean `public import` hygiene across all new modules.
5. After audit passes, add `AutoMath.WeakVarK2Pos.Statement` and `AutoMath.WeakVarK2Pos.Solution` to `AutoMath.lean` and verify `lake build AutoMath`.
6. Write concise factual report to `workspace/step36_report.md` and `workspace/step36_verdict.json`. Do NOT `git commit` or `git push`.
