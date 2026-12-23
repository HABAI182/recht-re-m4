# Step 33: Lean 4 Formalization of `AutoMath/UpperBoundFactor3` (General-`m` Factor-3 Upper-Side Lower Bound $n_0^+(m) \ge \lceil 3/(1 - \cos(2\pi/m))\rceil$)

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\recht_re4`.
- **PARALLEL SAFETY (CRITICAL)**: Two sibling workers (`step31`, `step32`) are running pure-Python tasks simultaneously.
  - You are the **SOLE owner** of `lake build`, `AutoMath/UpperBoundFactor3/`, `src/s33_*`, `workspace/s33_*`, `workspace/step33_*`.
  - **DO NOT touch** any of the 10 frozen Lean modules (`RechtRe4`, `RechtRe5`, `RechtRe5Upper`, `RechtReL7Core`, `RechtRe6`, `RechtRe7`, `RechtReP0Core`, `RechtRe8`, `WeakVar77`, `WeakVarK2`, `WeakVarK2Sharp`).
  - **DO NOT touch** `src/s31_*`, `src/s32_*`, `workspace/s31_*`, `workspace/s32_*`.
  - Only update `AutoMath.lean` AFTER `audit_lean.py --mode full --strict-lint` passes!

## Mathematical Target (Already Proved & Refereed `122/122 PASS` in Step 17!)
Read the exact refereed statement and proof of the **Factor-3 Upper-Side Lower-Bound Theorem** ($S^{(n-2,2)}$ equivariant family) in `paper/recht_re_unified.tex` and `workspace/s16_referee_report.md` (and any corresponding Python verification script in `src/` from Steps 16–17).

Summary of the theorem (verify exact hypotheses, constants, and dimension from `paper/recht_re_unified.tex` before writing `Statement.lean`!):
- For general product length $m$ and matrix count $n$ ($m \le n$) and dimension $d \ge d_0(n)$ (the dimension of $1 \oplus S^{(n-1,1)} \oplus S^{(n-2,2)}$, i.e., $1 + \binom{n}{2}$ or $n(n-1)/2$ — verify exact realization in `paper/recht_re_unified.tex`!):
- Define the general-$m$ first Recht–Ré upper-side property cleanly using Mathlib `Matrix.Norms.L2Operator` on `Matrix (Fin d) (Fin d) ℂ` (or `ℝ` embedded into `ℂ` so it matches `RechtRe6`/`RechtRe7`/`RechtRe8` 100% — prove the failure over `ℂ` using real symmetric PSD matrices, which immediately gives failure over `ℂ` AND `ℝ`!):
  ```lean
  noncomputable def avgDistinct (m n d : ℕ) (A : Fin n → Matrix (Fin d) (Fin d) ℂ) :
      Matrix (Fin d) (Fin d) ℂ :=
    ((n.descFactorial m : ℝ)⁻¹) •
      ∑ t : Fin m → Fin n with Function.Injective t, (List.ofFn fun i => A (t i)).prod

  def RechtReUpperHolds (m n d : ℕ) : Prop :=
    ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ, (∀ i, (A i).PosSemidef) →
      (‖avgAll n d A‖ ^ m • (1 : Matrix (Fin d) (Fin d) ℂ) - avgDistinct m n d A).PosSemidef
  ```
- **Target Theorem (`TargetProp`)**:
  Prove for ALL $m \ge 3$ (or $m \ge 7$ — whichever exact threshold the $S^{(n-2,2)}$ proof holds for; check exact condition in `paper/recht_re_unified.tex`, e.g., $3 \le m \le n$ and $(n : \mathbb{R}) * (1 - \cos(2\pi / m)) < 3$, or exact range where the proof is sharpest and cleanest!) and ALL $d \ge d_0(n)$:
  `¬ RechtReUpperHolds m n d` (and hence also `¬ RechtReHolds m n d`!), PLUS the explicit asymptotic corollary `(3 : ℝ) / (2 * Real.pi ^ 2) * (m : ℝ) ^ 2 < n_0^+` (i.e., if `RechtReUpperHolds m n d` holds for `m <= n` and `d >= d_0(n)`, then `3 / (1 - Real.cos (2 * Real.pi / m)) ≤ n`, and for `m ≥ 7`, `(3 : ℝ) / (2 * Real.pi ^ 2) * (m : ℝ) ^ 2 < n`).

## Engineering & Elegance Guidelines
- **Pure conceptual proof — ZERO huge data files, ZERO `native_decide`, ZERO `sorry`, ZERO warnings!**
- Since the construction is an explicit $S_n$-equivariant family on the pair space $\mathbb{R} \oplus \mathbb{R}^{\binom{[n]}{2}}$ (with explicit rank-1 / Gram outer products, manifestly PSD!), you can work directly with the explicit concrete basis (`Unit ⊕ {p : Fin n × Fin n // p.1 < p.2}` or `Fin (1 + n * (n - 1) / 2)`), compute the action of $A_i$ on the invariant subspace / test vector directly by clean finite sums, and prove the trigonometric positivity condition (`cos(2*pi/m)` / Chebyshev or explicit linear recurrence eigenvalue!) cleanly in Mathlib!
- Include `hypotheses_nonvacuous` and `norm_eq_opNorm` in `Statement.lean` matching `RechtRe8/Statement.lean`!

## Verification & Audit Requirements
1. Build with `$env:AUTOMATH_LEAN_MEMORY_MB='4096'; lake build AutoMath.UpperBoundFactor3.Solution`.
2. Save SHA256 of `AutoMath/UpperBoundFactor3/Statement.lean` to `workspace/s33_upperfactor3_sha256.txt`.
3. Run `D:\python\python.exe scripts\audit_lean.py --mode full --lean-root D:\AutoMath\recht_re4 --mod-name UpperBoundFactor3 --stmt-hash <SHA> --strict-lint --out-json workspace/s33_upperfactor3_audit.json`.
4. Confirm `passed: true`, 0 `sorry`, 0 warnings, ONLY `{Classical.choice, Quot.sound, propext}`, ZERO `native_decide`, ZERO unused imports / `public import` issues.
5. After audit passes, add `AutoMath.UpperBoundFactor3.Statement` and `AutoMath.UpperBoundFactor3.Solution` to `AutoMath.lean` and verify `lake build AutoMath`.
6. Write concise factual report to `workspace/step33_report.md` and `workspace/step33_verdict.json`. Do NOT `git commit` or `git push`.
