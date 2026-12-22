# Project `recht_re4` — Step 6B: Complete Zero-`sorry` Lean 4 Formalization of `AutoMath/RechtRe5/Solution.lean` ($m = 5$ Exact Threshold)

`AutoMath/RechtRe5/Statement.lean` is **FROZEN** (SHA256: `354b5d69189896e00bb2167a9936722d48ccec6dde507fe23fa801ac833a99af`).
**ABSOLUTE RULES**:
1. NEVER modify `AutoMath/RechtRe5/Statement.lean`!
2. NEVER modify ANY of the 9 files in `AutoMath/RechtRe4/`! (You MAY `import AutoMath.RechtRe4.Blocks`, `AutoMath.RechtRe4.Certificate`, `AutoMath.RechtRe4.SumIdentities`, `AutoMath.RechtRe4.Positivity`, `AutoMath.RechtRe4.Solution` read-only whenever cleanly reusable!)

Read FIRST:
1. `CLAUDE.md`
2. `AutoMath/RechtRe5/Statement.lean`
3. `AutoMath/RechtRe4/Solution.lean`, `Blocks.lean`, `SumIdentities.lean`, `Certificate.lean`, `AlgebraicIdentity.lean`
4. `workspace/m5_blueprint.md`, `workspace/m5_certificate_exact.json`, `workspace/m5_ldlt_exact.json`, `workspace/m5_referee_r1_report.md`, `workspace/m5_referee_r2_report.md` (note: Referee R2 already test-compiled the `n = 5` disproof in `workspace/scratch/m5_r2_threshold_*.lean`, AND Referee R1 verified `CFC.norm_pow` for `‖P ^ 5‖ = ‖P‖ ^ 5`!).

## Hard Rules (Non-Negotiable)
- **Zero Forbidden Tokens** in ALL `.lean` files under `AutoMath/RechtRe5/`: NO `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `partial`, `sorryAx`.
- **Standard Axioms Only**: `#print axioms AutoMath.RechtRe5.target_proof` MUST contain ONLY a subset of `{propext, Classical.choice, Quot.sound}`.
- **Minimal Targeted Imports & Zero Warnings**: NEVER use `import Mathlib` or `import Mathlib.Tactic`. Zero compiler warnings, zero unused imports across ALL new modules!
- **Smart Code Generation**: Adapt `src/gen_cert.py` / `src/gen_pos.py` into `src/m5_gen_cert.py` / `src/m5_gen_pos.py` to emit exact rational polynomials in `s = n - 6` (`0 ≤ s`) from `workspace/m5_certificate_exact.json` & `workspace/m5_ldlt_exact.json` cleanly into Lean 4 — recall ALL 29 nonzero pivots have purely nonnegative coefficients in `s = n - 6` (pure `positivity` goals!), and every proof must run purely inside Lean 4 (`ring`, `field_simp`, `positivity`, `linarith`, `Finset.sum_*`).

## Clean Modular Architecture under `AutoMath/RechtRe5/`
1. **`AutoMath/RechtRe5/Certificate.lean`** & **`AutoMath/RechtRe5/Positivity.lean`**:
   - Exact U5 and L5 rational-in-$n$ `Cert` definitions (`n = s + 6`, `0 ≤ s`), reusing `AutoMath.RechtRe4.Cert` / `IsGram` if compatible!
   - Exact entry-by-entry $L D L^T = G$ proofs (clearing denominators per entry so `ring` runs fast!) and `certU5_nonneg`, `certL5_nonneg` for `0 ≤ s`.
2. **`AutoMath/RechtRe5/UpperWords.lean`**, **`LowerWords.lean`**, **`AlgebraicIdentity.lean`**:
   - Reuse `AutoMath.RechtRe4.Blocks` & `SumIdentities` directly!
   - Prove the exact symbolic-in-$n$ length-$\le 5$ noncommutative identity for BOTH U5 and L5 (`c5 • 1 - eps • distinctSum5 A = total cert N A P T` for `6 ≤ n`):
     - Notice for $m = 5$, length-4 words cancel to `0`, and length-5 words match `-eps • D_k` where `D_k = ∑_{a,b,c,d ∈ O_k distinct} A_a A_b A_k A_c A_d`, with `∑_k D_k = distinctSum5 A`!
3. **`AutoMath/RechtRe5/Counterexample.lean`**:
   - Prove `∀ d : ℕ, 2 ≤ d → ¬ RechtRe5Holds 5 d` using the exact five $2 \times 2$ Gaussian-integer rank-1 matrices (`sum = 46 I_2`, witness vector `w = (1, 1)` giving `7969056 * 3125 = 24903300000 > 24715557120 = 120 * 46^5`) + zero-padding to every `d ≥ 2`! (Zero `native_decide`, zero `sorry`, standard axioms only!)
4. **`AutoMath/RechtRe5/Solution.lean`**:
   - Combine `Positivity` + `AlgebraicIdentity` + `norm_le_of_posSemidef` + scaling (`‖P ^ 5‖ = ‖P‖ ^ 5` via `CFC.norm_pow` / `IsSelfAdjoint`) to prove `∀ n d, 6 ≤ n → 1 ≤ d → RechtRe5Holds n d`;
   - Combine with `Counterexample` to prove **`theorem target_proof : TargetProp`** (and export `theorem exact_threshold : ∀ n d, 5 ≤ n → 2 ≤ d → (RechtRe5Holds n d ↔ 6 ≤ n)` as a clean bonus corollary!).
5. Update `AutoMath.lean` to import `AutoMath.RechtRe5.Solution` (keeping `AutoMath.RechtRe4.Solution` intact!).

## Mandatory Final Verification Gate
1. Run full zero-trust audit on **BOTH** `RechtRe5` AND `RechtRe4` (confirming `RechtRe4` is untouched!):
   ```powershell
   $env:AUTOMATH_LEAN_MEMORY_MB = '4096'
   D:\python\python.exe scripts\audit_lean.py --mode full --lean-root D:\AutoMath\recht_re4 --mod-name RechtRe5 --stmt-hash 354b5d69189896e00bb2167a9936722d48ccec6dde507fe23fa801ac833a99af --strict-lint --out-json workspace\m5_audit_full.json
   ```
2. Check ALL modules under `AutoMath/RechtRe5/` for zero forbidden tokens, zero compiler warnings, and zero unused imports!
3. Write `workspace/m5_lean_build_verdict.json`:
   ```json
   {
     "phase": "step6b_m5_lean4_solution",
     "audit_full_passed": true,
     "statement_sha256_verified": "354b5d69189896e00bb2167a9936722d48ccec6dde507fe23fa801ac833a99af",
     "rechtre4_unchanged": true,
     "axioms_used": ["propext", "Classical.choice", "Quot.sound"],
     "warnings_count": 0,
     "unused_imports_count": 0,
     "modules": [],
     "summary": "..."
   }
   ```
   (If approaching turn 55 with any module unfinished, commit compiling progress and write `"audit_full_passed": false` with exact remaining lemmas so a continuation turn can finish cleanly.)
