# Step 26: Lean 4 Formalization of `AutoMath/WeakVarK2Sharp` (Sharp Negative Side `n >= 39` + Sharp Lemma K)

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\recht_re4`.
- **PARALLEL SAFETY (CRITICAL)**: Other workers are running simultaneously on pure-Python tasks (`src/s25_*`, `src/s27_*`, `src/s28_*`).
  - You are the **SOLE owner** of `lake build`, `AutoMath/WeakVarK2Sharp/`, `src/s26_*`, `workspace/s26_*`, `workspace/step26_*`.
  - **DO NOT touch** `AutoMath.lean` (Wait: leave `AutoMath.lean` untouched or add `import AutoMath.WeakVarK2Sharp` ONLY at the very end after `lake build AutoMath.WeakVarK2Sharp` passes).
  - **DO NOT touch** any of the 8 frozen Lean modules (`RechtRe4`, `RechtRe5`, `RechtRe5Upper`, `RechtRe6`, `RechtRe7`, `RechtReL7Core`, `WeakVar77`, `WeakVarK2`).
  - **DO NOT touch** `src/s25_*`, `src/s27_*`, `src/s28_*`, `workspace/s25_*`, `workspace/s27_*`, `workspace/s28_*`.

## Primary Mission: Clean, Zero-`sorry` Lean 4 Module `AutoMath/WeakVarK2Sharp`
Inspect `AutoMath/WeakVarK2/Statement.lean` and `AutoMath/WeakVarK2/Solution.lean` first to reuse the EXACT definitions of `WeakVarHolds` (or define identical, cleanly aligned Mathlib `Matrix.Norms.L2Operator` / PSD quadratic-form statements matching `WeakVarK2/Statement.lean`).

### Part A (MUST FINISH & PASS FULL AUDIT): Sharp Counterexample Theorem for ALL `n >= 39`
Prove in `AutoMath/WeakVarK2Sharp/Statement.lean` + `Solution.lean` (and helper modules as needed, e.g. `PairModel.lean`, `Data.lean`):
```lean
def TargetProp : Prop :=
  ∀ n d : ℕ, 39 ≤ n → 1 + n * (n - 1) ≤ d → ¬ WeakVarHolds n 2 d
```
(Reuse `WeakVarHolds` directly from `AutoMath.WeakVarK2.Statement` or confirm exact definitional match so zero duplicate definitions exist!)

**Architecture (clean, minimal patches, ZERO `native_decide`):**
1. **For `n >= 52`**: Directly invoke `AutoMath.WeakVarK2.target_proof` (since `n - 1 ≤ 1 + n * (n - 1) ≤ d`)! Zero duplication!
2. **For `39 <= n <= 51`** (13 integers):
   - Build ONE clean general-`n` Lean 4 theorem (`PairModel.lean`) for the 10-parameter $S_n$-equivariant ordered-pairs model on $V = \mathbb{R} \oplus \mathbb{R}^{[n]_2}$ (dimension $1 + n(n-1)$):
     - Explicit matrices $A_a = g_a g_a^T + \sum_{c \ne a} w_{ac} w_{ac}^T$ (clearly PSD by construction as sums of rank-1 outer products!),
     - Prove explicitly that if the rational parameters $(g, w, \mu)$ satisfy the exact finite polynomial inequalities (PSD of $\mu I - T$ on the 4 $S_n$-isotypic blocks $(n), (n-1,1), (n-2,2), (n-2,1,1)$ via explicit $2 \times 2$ / $1 \times 1$ exact congruence / Cholesky, plus strict excess $\langle \psi, (W - (1 - 1/n)\mu I)\psi \rangle > 0$), then `¬ WeakVarHolds n 2 d` for all $d \ge 1 + n(n-1)$ (zero-padding to arbitrary $d$)!
   - Instantiate this ONE general-`n` theorem on the 13 exact rational parameter tuples for `n = 39..51`:
     - Read `workspace/s23_k2_witness_n39.json` through `n49.json` (already independently audited PASS!),
     - For `n = 50, 51`, extract exact rational parameters from `src/s24_k2_uniform_pairs.py` (rounding into your own `src/s26_gen_weakvar_sharp.py` without touching `s25_*`).
   - Verify all 13 rational minor/excess inequalities cleanly in Lean (`norm_num` or exact integer `decide +kernel`, zero `native_decide`, zero `sorry`, zero warnings).

### Part B (STRETCH GOAL — If Part A passes full audit with turns remaining): Formalize Sharp Lemma K!
In `AutoMath/WeakVarK2Sharp/LemmaK.lean`, formalize the sharp operator inequality (proved & refereed in Step 17, see `workspace/s16_referee_report.md` / `paper/recht_re_unified.tex` for the exact clean Cauchy-Schwarz / spectral proof!):
$$\lambda_{\max}(P)^2 \le \frac{\sqrt{n} + 1}{2} \, \lambda_{\max}(T)$$
(or equivalently, in square-root-free / rational-bound form for all PSD matrices $A_1, \dots, A_n \in M_d(\mathbb{R})$ with $P = \sum_a A_a^2$ and $T = \sum_{a,b} A_b A_a^2 A_b$:
for any rational $c > 0$ with $2 c^2 - 1 > 0$ and $(2 c^2 - 1)^2 \ge n$, if $T \preceq \mu I$ then $P \preceq c \sqrt{\mu} I$, or in homogeneous quadratic-form form $\langle v, P v \rangle^2 \le \frac{\sqrt{n}+1}{2} \|v\|^2 \cdot \lambda_{\max}(T)$).
Formalizing Lemma K in Lean 4 removes the ONLY remaining hand-proved lemma on the `k = 2` positive side (`n = 29..38`)!

## Verification & Audit Requirements
1. Build with `$env:AUTOMATH_LEAN_MEMORY_MB='4096'; lake build AutoMath.WeakVarK2Sharp`.
2. Compute SHA256 of `AutoMath/WeakVarK2Sharp/Statement.lean` and save to `workspace/s26_weakvark2sharp_sha256.txt`.
3. Run `D:\python\python.exe scripts\audit_lean.py --mode full --lean-root D:\AutoMath\recht_re4 --mod-name WeakVarK2Sharp --stmt-hash <SHA> --strict-lint --out-json workspace/s26_weakvark2sharp_audit.json` (confirm `passed: true`, 0 `sorry`, 0 warnings, ONLY `{Classical.choice, Quot.sound, propext}`, ZERO `public import` hygiene issues).
4. Write concise summary to `workspace/step26_report.md` and `workspace/step26_verdict.json`. Do NOT run `git commit` or `git push`.
