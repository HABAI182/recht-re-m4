# Project `recht_re4` — Step 6A: Freeze `AutoMath/RechtRe5/Statement.lean` (Exact Threshold for $m = 5$)

Both independent hostile referee rounds (`workspace/m5_referee_r1_verdict.json` and `workspace/m5_referee_r2_verdict.json`) for the **$m = 5$ Recht–Ré exact threshold theorem** have **PASSED** with zero blocking issues!

**ABSOLUTE RULE**: NEVER modify ANY file in `AutoMath/RechtRe4/` (all 9 modules of `RechtRe4` are frozen & audited!). Put all new $m = 5$ Lean 4 modules cleanly under `AutoMath/RechtRe5/`.

Read FIRST:
1. `CLAUDE.md`
2. `AutoMath/RechtRe4/Statement.lean` (follow the EXACT same style, `module`, `Matrix.Norms.L2Operator`, clean header!)
3. `workspace/m5_referee_r1_report.md` and `workspace/m5_referee_r2_report.md` (including any scratch proof notes for `n = 5`!)

## Step 6A Mission (ONLY `AutoMath/RechtRe5/Statement.lean` — NO `Solution.lean` yet!)
1. Author **`AutoMath/RechtRe5/Statement.lean`** defining:
   - `distinctSum5 {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := ∑ f : Fin 5 ↪ Fin n, A (f 0) * A (f 1) * A (f 2) * A (f 3) * A (f 4)`
   - Clean reusable predicate `RechtRe5Holds (n d : ℕ) : Prop`:
     ```lean
     ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ, (∀ i, (A i).PosSemidef) →
       ‖((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4))⁻¹ • distinctSum5 A‖ ≤
         ‖((n : ℝ)⁻¹ • ∑ i, A i) ^ 5‖
     ```
   - **`def TargetProp : Prop`** stating the **COMPLETE, EXACT THRESHOLD FOR $m = 5$**:
     1. Positive direction for ALL $n \ge 6$ and ALL $d \ge 1$: `∀ n d : ℕ, 6 ≤ n → 1 ≤ d → RechtRe5Holds n d`
     2. Exact sharpness / negative direction at $n = 5$ for EVERY $d \ge 2$: `∀ d : ℕ, 2 ≤ d → ¬ RechtRe5Holds 5 d`
     (Together, this immediately yields the clean biconditional `∀ n d : ℕ, 5 ≤ n → 2 ≤ d → (RechtRe5Holds n d ↔ 6 ≤ n)` — include that clean corollary or put BOTH clauses cleanly in `TargetProp`!)
   - `theorem norm_eq_opNorm`: confirming `Matrix.Norms.L2Operator` equals the Euclidean $\ell^2$ operator norm.
   - `theorem card_quintuples {n : ℕ} (hn : 5 ≤ n)`: proving `(Fintype.card (Fin 5 ↪ Fin n) : ℝ) = n*(n-1)*(n-2)*(n-3)*(n-4)`.
   - **`theorem hypotheses_nonvacuous`**: witnessing a nontrivial pairwise non-commuting 6-tuple of $2 \times 2$ complex Hermitian PSD matrices (`n = 6, d = 2`).
2. Update `AutoMath.lean` to also import `AutoMath.RechtRe5.Statement` (keeping `AutoMath.RechtRe4.Solution` intact!).
3. Run the mechanical audit gate (with `AUTOMATH_LEAN_MEMORY_MB=4096`):
   ```powershell
   D:\python\python.exe scripts\audit_lean.py --mode statement --lean-root D:\AutoMath\recht_re4 --mod-name RechtRe5 --out-json workspace\m5_audit_statement.json
   ```
   Confirm exit code `0`, ZERO warnings, ZERO forbidden tokens, ONLY `{propext, Classical.choice, Quot.sound}` axioms!
4. Confirm ALL 9 files in `AutoMath/RechtRe4/` remain byte-identical!
5. Record exact SHA256 of `AutoMath/RechtRe5/Statement.lean` in `workspace/m5_statement_freeze.json`:
   ```json
   {
     "phase": "step6a_m5_freeze_statement",
     "statement_path": "AutoMath/RechtRe5/Statement.lean",
     "statement_sha256": "<exact hex>",
     "audit_statement_passed": true,
     "rechtre4_unchanged": true,
     "axioms": ["propext", "Classical.choice", "Quot.sound"],
     "warnings_count": 0,
     "ready_for_solution": true
   }
   ```
