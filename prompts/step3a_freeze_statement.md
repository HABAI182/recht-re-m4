# Project `recht_re4` — Step 3A: Primary-Source Verification (1202.4184) & Freeze `Statement.lean`

Both independent hostile referee rounds (`workspace/referee_r1_verdict.json` and `workspace/referee_r2_verdict.json`) have **PASSED** with zero blocking issues!
Before writing ANY proof in `Solution.lean`, your job in Step 3A is to:
1. Verify the **exact** 2012 Recht–Ré conjecture statement directly from the downloaded original LaTeX source in `papers/1202.4184_src/` (and update `workspace/conjecture_contract.md` so every historical/status claim is 100% accurate and matches `papers/1202.4184_src/` and `papers/2612.13728_src/`).
2. Author and mechanically verify **`AutoMath/RechtRe4/Statement.lean`** (and `AutoMath.lean`) in our isolated Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) project on `D:\AutoMath\recht_re4`, passing `python scripts/audit_lean.py --mode statement` with ZERO warnings, ZERO forbidden tokens, and ONLY standard axioms!

## Hard Rules (Non-Negotiable)
- **NO `Solution.lean` yet** — Step 3A ONLY creates & verifies `AutoMath/RechtRe4/Statement.lean` (plus `AutoMath.lean`).
- **Exact Statement Fidelity (Zero Cheating / Zero Ambiguity)**:
  - Check `papers/1202.4184_src/` carefully (specifically Conjecture 1 / main noncommutative AM–GM conjecture AND note whether a second symmetrized inequality exists in 1202.4184 — report clearly in `workspace/statement_freeze.json` and `workspace/conjecture_contract.md`!).
  - In `AutoMath/RechtRe4/Statement.lean`, state `TargetProp : Prop` as the **exact, unambiguous Recht–Ré $m = 4$ operator-norm inequality for ALL $n \ge 4$, ALL dimensions $d \ge 1$, and ALL $d \times d$ complex Hermitian positive semidefinite matrices $A : \mathrm{Fin}\, n \to \mathrm{Matrix}\,(\mathrm{Fin}\, d)\,(\mathrm{Fin}\, d)\,\mathbb{C}$**:
    $$\left\| \frac{1}{n(n-1)(n-2)(n-3)} \sum_{\substack{i_1, i_2, i_3, i_4 \in \mathrm{Fin}\, n \\ \text{pairwise distinct}}} A_{i_1} A_{i_2} A_{i_3} A_{i_4} \right\|_{\mathrm{op}} \le \left\| \left(\frac{1}{n} \sum_{i \in \mathrm{Fin}\, n} A_i\right)^4 \right\|_{\mathrm{op}}.$$
  - **CRITICAL NORM CHECK**: You MUST use the **true Euclidean $\ell^2$ operator norm** on `Matrix (Fin d) (Fin d) ℂ` — specifically `‖(M.toEuclideanLin).toContinuousLinearMap‖` (or Mathlib's `Matrix.l2OpNorm` / `WithLp.equiv 2 (Fin d → ℂ)` operator norm — inspect Mathlib `v4.36.0` first to pick the cleanest, canonical Mathlib definition of the $\ell^2 \to \ell^2$ spectral/operator norm!). NEVER use Frobenius norm or entrywise max norm (`Pi.norm`)!
  - **Clean Index Sum**: Avoid natural-number subtraction or division pitfalls! Write the sum over injective maps `f : Fin 4 ↪ Fin n` (or `(Finset.univ.filter ...)` / `Fintype.card` = `n*(n-1)*(n-2)*(n-3)`), and use real scalars `((n : ℝ) * (n - 1) * (n - 2) * (n - 3))⁻¹` or cast `n : ℝ` cleanly!
  - **Non-Vacuity Witness (`hypotheses_nonvacuous`)**: Prove `theorem hypotheses_nonvacuous` exhibiting an explicit nontrivial tuple of $n = 4$ non-commuting $2 \times 2$ complex Hermitian PSD matrices (e.g., two non-commuting rank-1 projections / Zhao's matrices or simple diagonal + rank-1 matrices) satisfying `4 ≤ n`, `1 ≤ d`, `∀ i, (A i).PosSemidef`, AND `A 0 * A 1 ≠ A 1 * A 0` (proving the statement is genuinely non-commutative and non-vacuous!).
  - **Minimal Targeted Imports**: NEVER use `import Mathlib` or `import Mathlib.Tactic`. Import ONLY the minimal Mathlib submodules needed. Zero compiler warnings!
- **Run Mechanical Gate**:
  - Run `D:\python\python.exe scripts\audit_lean.py --mode statement --project-root D:\AutoMath\recht_re4 --module RechtRe4` (check `scripts/audit_lean.py --help` first for exact CLI flags!).
  - Confirm exit code `0` (`PASS`), ZERO forbidden tokens, ONLY `{propext, Classical.choice, Quot.sound}` axioms.
  - Record the exact SHA256 of `AutoMath/RechtRe4/Statement.lean` in `workspace/statement_freeze.json`!

## Required Deliverables
1. Updated `workspace/conjecture_contract.md` (100% aligned with `papers/1202.4184_src/` and `papers/2612.13728_src/`).
2. `AutoMath.lean` importing `AutoMath.RechtRe4.Statement`.
3. `AutoMath/RechtRe4/Statement.lean` passing `audit_lean.py --mode statement` with 0 warnings.
4. `workspace/statement_freeze.json` with:
   ```json
   {
     "phase": "step3a_freeze_statement",
     "verified_against_1202_4184": true,
     "second_inequality_in_1202_4184_note": "...",
     "statement_path": "AutoMath/RechtRe4/Statement.lean",
     "statement_sha256": "<exact hex>",
     "audit_statement_passed": true,
     "norm_definition_used": "<exact Mathlib l2 operator norm>",
     "ready_for_solution": true
   }
   ```
