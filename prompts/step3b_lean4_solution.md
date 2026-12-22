# Project `recht_re4` — Step 3B: Complete Zero-`sorry` Lean 4 Formalization (`Solution.lean`)

`AutoMath/RechtRe4/Statement.lean` is **FROZEN** (SHA256: `8fdd6efbdf0f7f79e9a596b4536aed1b83b185560712e0c0f3cd7e1a4d935dd9`).
**ABSOLUTE RULE**: NEVER modify `AutoMath/RechtRe4/Statement.lean`!

Read these files first:
1. `CLAUDE.md`
2. `AutoMath/RechtRe4/Statement.lean`
3. `workspace/referee_r1_report.md` and `workspace/referee_r2_report.md`
4. `workspace/certificate_exact.json` and `workspace/ldlt_exact.json`

## Hard Rules (Non-Negotiable)
- **Zero Forbidden Tokens** in ALL `.lean` files (`Statement.lean`, `Solution.lean`, and any helper modules): NO `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `partial`, `sorryAx`.
- **Standard Axioms Only**: `#print axioms AutoMath.RechtRe4.target_proof` MUST contain ONLY a subset of `{propext, Classical.choice, Quot.sound}`.
- **Minimal Targeted Imports & Zero Warnings**: NEVER use `import Mathlib` or `import Mathlib.Tactic`. Leave ZERO compiler warnings, unused variables, unused tactics, or unused imports!
- **Smart Code Generation**: You may write a small Python generator script in `src/` to emit the exact rational coefficients/polynomials from `workspace/certificate_exact.json` and `workspace/ldlt_exact.json` cleanly into Lean 4 (avoiding hand-transcription typos on 16-digit coefficients!), and then prove EVERY generated lemma purely inside Lean 4 using standard tactics (`ring`, `field_simp`, `positivity`, `nlinarith`, `simp`, `Finset.sum_*`) — zero `native_decide`, zero external axioms!
- **Build Hygiene**: Always check `lake build` incrementally module-by-module so compilation stays fast and clean (`AUTOMATH_LEAN_MEMORY_MB` or normal `lake build`). Do NOT leave long-running or hanging builds.

## Recommended Clean Modular Architecture
1. **`AutoMath/RechtRe4/Positivity.lean`**:
   - Parameterize $n = s + 4$ ($s : \mathbb{R}$, $0 \le s$) so there is ZERO natural-number subtraction truncation!
   - Define the 12 real symmetric Gram matrices $G$ (U4 and L4) and their exact rational $LDL^T$ factors from `workspace/ldlt_exact.json` (dropping the 0-pivot 5th summand for the three rank-4 blocks `U:A1_triv`, `U:A1_std`, `L:A1_std`!).
   - Prove entry-by-entry `G i j = ∑ r, L i r * D r * L j r` (clearing denominators explicitly per entry so `ring` closes instantly even for the degree-21 pivot of `L:A1_triv`!).
   - Prove every denominator $> 0$ and every pivot $D_r(s) \ge 0$ for $0 \le s$ (for the one mixed-sign pivot in `L:A0_triv`, use Referee R2's 1-line identity `1600 * (400 * s ^ 2 - 1534 * s + 2288) = (800 * s - 1534) ^ 2 + 1307644`!).
   - Prove the Hermitian PSD quadratic-form lemma: for real symmetric `G = L D L^T` with `D r ≥ 0`, complex matrices `e : Fin m → Matrix (Fin d) (Fin d) ℂ`, and `A.PosSemidef`,
     `(∑ i, ∑ j, ((G i j : ℝ) : ℂ) • (e i)ᴴ * A * (e j)).PosSemidef`!
2. **`AutoMath/RechtRe4/AlgebraicIdentity.lean`**:
   - State and prove the exact symbolic-in-$n$ noncommutative identity for BOTH `eps = +1` (U4) and `eps = -1` (L4), for ALL `n ≥ 4`, ALL `d`, and ALL `A : Fin n → Matrix (Fin d) (Fin d) ℂ` (with `A_0 := 1 - ∑ i, A i`):
     - Use the reduced four-index weights for `k ≥ 1` (`1 / (2 * (n - 2))` for U4 and `(2*n^2 - 14*n + 25) / (2 * (n - 2) * (n - 3)^2)` for L4) so `n = 4` has NO `0/0` case split (the distinct-4-tuple sum over `O_k` is simply empty at `n = 4`!).
     - **Cleanest Proof Strategy for the Finset-Sum Identity**:
       Express every term on BOTH sides in terms of a canonical finite basis of $S_n$-invariant Finset sums of words of length $\le 5$ (the 41 occurring distinct-index patterns — or even cleaner, the ~20–30 elementary power/alternating sums like `P = ∑ A_i`, `P2 = ∑ A_i^2`, `∑ A_i P A_i`, `∑_{i≠j} A_i A_j A_i`, etc. — whichever makes the Lean `Finset.sum` splitting lemmas shortest and fastest to compile!).
       Then the final algebraic match for each word pattern is a pure scalar rational-function identity in `n` (closed by `field_simp; ring`!).
3. **`AutoMath/RechtRe4/Solution.lean`**:
   - Import `AutoMath.RechtRe4.Statement`, `AutoMath.RechtRe4.Positivity`, `AutoMath.RechtRe4.AlgebraicIdentity` (minimal imports only!).
   - Combine `Positivity` + `AlgebraicIdentity` to prove on the slice `(1 - ∑ i, A i).PosSemidef`:
     - `((c n : ℂ) • 1 - S4 A).PosSemidef` AND `((c n : ℂ) • 1 + S4 A).PosSemidef`.
   - Prove `(S4 A).IsHermitian` (reversal bijection on injective 4-tuples `Fin 4 ↪ Fin n`!), and prove the Euclidean operator-norm bridge:
     - If `M.IsHermitian`, `(r • 1 - M).PosSemidef`, and `(r • 1 + M).PosSemidef` (`0 ≤ r`), then `opNorm M ≤ r`.
     - If `P.PosSemidef`, then `opNorm (P ^ 4) = (opNorm P) ^ 4` and `(opNorm P • 1 - P).PosSemidef`.
   - Handle `λ = opNorm (∑ i, A i)` (`λ = 0` implies every `A i = 0`, and `λ > 0` scales `A i` by `λ⁻¹` onto the slice!).
   - Prove **`theorem target_proof : TargetProp`**!
4. **Update `AutoMath.lean`** to import `AutoMath.RechtRe4.Solution` (so `lake build` builds everything cleanly!).

## Mandatory Final Verification Gate
1. Check `scripts/audit_lean.py --help` and run **`audit_lean.py --mode full`** against `AutoMath/RechtRe4/Statement.lean` (verifying frozen SHA256 `8fdd6efbdf0f7f79e9a596b4536aed1b83b185560712e0c0f3cd7e1a4d935dd9`) and `AutoMath/RechtRe4/Solution.lean` (AND check zero forbidden tokens & zero warnings across `Positivity.lean` and `AlgebraicIdentity.lean` too!).
2. Write `workspace/lean_build_verdict.json`:
   ```json
   {
     "phase": "step3b_lean4_solution",
     "audit_full_passed": true,
     "statement_sha256_verified": "8fdd6efbdf0f7f79e9a596b4536aed1b83b185560712e0c0f3cd7e1a4d935dd9",
     "axioms_used": ["propext", "Classical.choice", "Quot.sound"],
     "warnings_count": 0,
     "unused_imports_count": 0,
     "modules": ["Statement.lean", "Positivity.lean", "AlgebraicIdentity.lean", "Solution.lean"],
     "summary": "..."
   }
   ```
   (If you approach turn 55 and any sub-module is still unfinished, commit clean compiling progress for completed modules, record exact remaining lemmas in `workspace/lean_build_verdict.json` with `"audit_full_passed": false`, and exit cleanly so a continuation turn can finish without losing work!)
