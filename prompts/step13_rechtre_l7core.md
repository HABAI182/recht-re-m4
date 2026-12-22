# Step 13: Build Shared `AutoMath/RechtReL7Core/` Lean 4 Engine + Certificate Code Generator (`src/l7_gen_lean.py`) for BOTH `RechtRe6` and `RechtRe7`

You are working in `D:\AutoMath\recht_re4` with Lean 4 (`v4.36.0` + Mathlib `v4.36.0`), `AUTOMATH_LEAN_MEMORY_MB=4096`, and Python `D:\python\python.exe`.

**STRICT ISOLATION & ZERO-TRUST RULES**:
1. **DO NOT** touch or modify ANY file inside `AutoMath/RechtRe4/`, `AutoMath/RechtRe5/`, or `AutoMath/WeakVar77/` (all three are frozen and audited!).
2. **DO NOT** write any files to `C:`.
3. **ZERO SHORTCUTS**: NO `sorry`, NO `admit`, NO `axiom`, NO `native_decide`, NO `unsafe`, NO `implemented_by`. Standard 3 axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`). Zero warnings, zero unused imports (`lake build` must succeed cleanly with 0 warnings!).

---

## Context & Required Reading
Read these two blueprints first (they have the exact math, kernel checker, and benchmarked Lean 4 findings!):
1. `D:\AutoMath\recht_re4\workspace\duet_m6_lean4_dyadic_sdd_report.md` — Complete pure-`Int` triangular dyadic SDD operator lemma (Theorem E, `decide +kernel` on `List (List Int)`) + ZERO-rep-theory 14-feature Frame (Gram) Bridge `(★)`!
2. `D:\AutoMath\recht_re4\workspace\m7_referee_r2_report.md` (§3–§4) — Confirms Option A works directly on frame matrices $N_\lambda$ for BOTH `m = 6` and `m = 7`, and already tested `checkSDD` with `decide +kernel` on all 28 `m = 7` blocks!
3. Also check `AutoMath/RechtRe5/Statement.lean` and `AutoMath/RechtRe5/Solution.lean` (for exact Mathlib `v4.36.0` `Matrix.Norms.L2Operator` and `Matrix.PosSemidef` lemma names, plus `module` / `public import` / `set_option linter.style.header false` conventions!).

---

## Mission 1: Build & Fully Verify `AutoMath/RechtReL7Core/` (100% Reusable for `m = 6` AND `m = 7`!)

Build clean, modular, zero-`sorry`, zero-warning Lean 4 modules under `D:\AutoMath\recht_re4\AutoMath\RechtReL7Core\`:

1. **`ZPoly.lean`**:
   - Dense `List Int` polynomials (`add`, `mul`, `eval : List Int → ℤ → ℤ`, `evalR : List Int → ℝ → ℝ`, `ffact`, `shift`, `eqv`, `allNonneg`).
   - Exact soundness lemmas: `eval_add`, `eval_mul`, `eval_shift`, `allNonneg_evalR_nonneg` (`∀ s ≥ 0, allNonneg p = true → 0 ≤ evalR p s`), `eqv_sound`.
   - Structural recursion ONLY (kernel-fast `decide +kernel`, zero `Rat`).

2. **`SDD.lean`**:
   - Operator-form dyadic SDD positivity (Channel 14 Part 1):
     - `sdd_decomp`, `pair_psd`, `sdd_opPSD` (`∑ i, ∑ j, B i j • ((Y i)ᴴ * X * Y j)` is `PosSemidef` for Hermitian PSD `X : Matrix d d ℂ` whenever `B` is real symmetric diagonally dominant!).
     - `lowerTri_injective`, `lowerTri_rightInv` (15-line forward substitution, NO `det`!).
     - `sdd_cong_opPSD` (**Theorem E**: if `T` is lower-triangular with positive diagonal and `Tᵀ * C * T` is diagonally dominant, then `∑ a b, C a b • ((Z a)ᴴ * X * Z b)` is `PosSemidef`!).
     - Pure-`Int` structural-recursion kernel checker `checkSDD (k : Nat) (C T : IMat) : Bool` (note Referee R2 §4: storing only `C` and `T` works, OR storing `C, T, Tt, CT, B` if faster — benchmark whichever is faster in `decide +kernel`!) + `checkSDD_sound` connecting `checkSDD = true` to `sdd_cong_opPSD`!
     - Also `poly_sdd_opPSD`: if `N(s) = ∑_r s^r C_r` where each `C_r` passes `checkSDD`, then for all `n ≥ n0` (`s = n - n0 ≥ 0`), `∑ a b, (N(s) a b) • ((Z a)ᴴ * X * Z b)` is `PosSemidef`!

3. **`RGS.lean` & `WordOp.lean` & `Count.lean`**:
   - `RGS` canonicalization `canon : List Nat → List Nat`, `allRGS (L : Nat)`, `code : RGS → Nat`, balanced BST `IntTree` for `K` lookups (D1: $S_n$-invariance holds by definition!).
   - `wordOp` (`Matrix d d ℂ`), `patSum`, `expand_by_pattern` (`Finset.sum_fiberwise`!).
   - `card_pinned`: exact cardinality of injective tuples `p : Fin m → Fin n` matching pinned values on `dom` and avoiding `F` equals `(n - F.card - dom.card).descFactorial (m - dom.card)`.

4. **`L7Bridge.lean`**:
   - Define the 14 explicit feature families $\Psi_{\lambda, a}(p)$ (for `K_0` over `[n]` and `K_1` over `[n] \ {k}`, words of length $\le 3$) and their exact pattern-level Gram contraction `Egram` in `ZPoly`!
   - Prove the ONE generic soundness theorem (`frame_bridge_opPSD`):
     If the polynomial identity `(★)` holds in `ZPoly` for every ordered orbit of `(u, v)` (381 for `K_0`, 1,519 for `K_1`), `D(n) > 0`, `e_λ(n) > 0`, and each frame matrix `N^λ(n)` is operator-PSD (discharged by `poly_sdd_opPSD` or a point `checkSDD`!), then
     `∑ u v, K_0(u,v) • (wordOp u)ᴴ * A_0 * wordOp v` and `∑ k, ∑ u v, K_1^(k)(u,v) • (wordOp u)ᴴ * A_k * wordOp v` are `PosSemidef`!
   - Prove the ONE generic `opNorm_le_of_hermitian_bounds` + homogenization bridge (reusing the exact Mathlib `v4.36.0` `Matrix.Norms.L2Operator` bridge from `RechtRe4`/`RechtRe5`):
     For any `m : ℕ`, if `I + W_m` and `I - W_m` are `PosSemidef` whenever `∀ i, (A i).PosSemidef` and `∑ A_i ⪯ n • 1`, then `‖(n.descFactorial m : ℝ)⁻¹ • ∑_{inj} ∏ A‖ ≤ ‖(n : ℝ)⁻¹ • ∑ A‖ ^ m`!

5. **Compile & Smoke-Test `AutoMath.RechtReL7Core`**:
   - Add `AutoMath.RechtReL7Core` cleanly to `lakefile` / `AutoMath.lean` (WITHOUT modifying `RechtRe4`, `RechtRe5`, or `WeakVar77`).
   - Run `lake build AutoMath.RechtReL7Core` (`AUTOMATH_LEAN_MEMORY_MB=4096`) and verify **0 errors, 0 warnings, 0 `sorry`, only `{propext, Classical.choice, Quot.sound}`**!

---

## Mission 2: Write & Dry-Run the Certificate Data Generator `src/l7_gen_lean.py`

Write `D:\AutoMath\recht_re4\src\l7_gen_lean.py` so that given a uniform certificate pair (`m6_uniform_cert_{L,U}.json` OR `m7_uniform_cert_{L,U}.json`), it:
1. Solves the exact linear system `(★)` over $\mathbb{Q}(n)$ for all 14 frame matrices $N_\lambda(n)$ (for both `L` and `U`), verifies exact equation `(★)` on all 381 + 1,519 ordered orbits!
2. Computes exact `s = n - n_0` polynomial expansions of `N_\lambda(n)` (with minimal `n`-power multipliers and any single exact point split for `U:Ak_0`, just as verified in `m7_referee_r2_report.md` §3!), AND finds exact integer lower-triangular dyadic `T` with `T^T C T` strictly diagonally dominant for EVERY constant coefficient matrix `C`!
3. Verifies EVERY generated `C, T` matrix passes our exact `checkSDD` logic in Python BEFORE emitting Lean code, AND dry-runs generating the `m = 6` data summary (`workspace/step13_l7core_verdict.json`) showing exact matrix counts, bit sizes, and estimated `decide +kernel` build time for BOTH `m = 6` and `m = 7`!

---

## Required Outputs
1. Compiled, zero-`sorry`, zero-warning `AutoMath/RechtReL7Core/*.lean` passing `lake build` under 4 GB RAM!
2. Tested `src/l7_gen_lean.py` (with verified dry-run on BOTH `m = 6` and `m = 7` uniform certificates!).
3. `workspace/step13_l7core_verdict.json` summarizing every compiled module, `#print axioms` output, and dry-run stats for `RechtRe6` & `RechtRe7`!
