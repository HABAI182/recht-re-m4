# Project `recht_re4` — Step 4: arXiv LaTeX Paper, Bilingual Articles, Hygiene Audit & Repo README

The Lean 4 zero-`sorry` proof of the Recht–Ré first inequality (`bias-conj`) for $m = 4$ and ALL $n \ge 4$, ALL $d \ge 1$ has **PASSED `audit_lean.py --mode full --strict-lint`** (frozen `Statement.lean` SHA256 `8fdd6efbdf0f7f79e9a596b4536aed1b83b185560712e0c0f3cd7e1a4d935dd9`, 0 warnings, 0 unused imports, standard axioms only).

Read FIRST:
1. `CLAUDE.md` (especially Invariants 7 & 8: Zero-Hallucination Citations and Article vs. Telemetry Separation!)
2. `workspace/verified_citations.md`
3. `papers/2610.04874_src/mainV1.tex` (especially abstract, introduction, main theorem statements, and `main.bib` — check exact $m = 4$ and $m = 5$ status in Yimin Zhong's Oct 2026 paper!)
4. `papers/2612.13728_src/sections/introduction.tex` and `papers/1202.4184_src/amgm-tr.tex` (around lines 215–245)
5. `AutoMath/RechtRe4/Statement.lean`, `AutoMath/RechtRe4/Solution.lean`, `workspace/step1_proof_blueprint.md`, `workspace/referee_r1_report.md`, `workspace/referee_r2_report.md`.

**ABSOLUTE RULE**: NEVER modify `AutoMath/RechtRe4/Statement.lean` or any `.lean` file!

## Deliverables to Author & Audit

### 1. English arXiv-Grade LaTeX Preprint (`paper/recht_re_m4.tex` + `paper/references.bib`)
- Target style: `math.OC` / `math.FA` (clean `amsart` or `article` with `amsmath, amssymb, amsthm, hyperref, booktabs`).
- **Title**: Accurate, crisp, dignified (e.g., *The Recht–Ré Noncommutative Arithmetic–Geometric Mean Inequality for Products of Four Matrices*).
- **Rigorous Positioning (Zero Exaggeration)**:
  - Clearly state we prove the **first inequality** (`bias-conj`) of Recht–Ré (`arXiv:1202.4184`) for product length $m = 4$, **every $n \ge 4$**, **every dimension $d \ge 1$** (complex Hermitian PSD matrices, hence also real symmetric PSD), and remark that the exact same algebraic identity holds in any unital $C^*$-algebra.
  - Explicitly note that Recht–Ré's second degree-8 inequality (`weak-variance-conj` for $k = 4$) is NOT claimed here.
  - Accurately situate against verified literature (`1202.4184`, `1411.0333`, `1411.5058`, `2006.01510`, Zhong `2610.04874` covering $n \ge 8$ for $m = 4$, Zhao `2612.13728` disproving Zhang's stronger sufficient bound): our single explicit rational-in-$n$ $S_n$-symmetric NC-SOS certificate closes the remaining small-$n$ gap ($n = 6, 7$), replaces floating-point SDP checks at $n = 4, 5$ with exact rational certificates, and unifies ALL $n \ge 4$ in one uniform algebraic identity with machine-checked Lean 4 verification!
- **Complete Self-Contained Proof**:
  - Reduction to the slice $\sum_{i=1}^n A_i \preceq I$ with $A_0 = I - \sum_{i=1}^n A_i \succeq 0$ (including $P = 0$ and Hermitian spectral bound).
  - Exact definition of the $S_n$-invariant word blocks (`triv`, `std`, `sym2`) and exact reduced four-index weights (explaining cleanly why $n = 4$ has an empty 4-tuple sum with no $0/0$).
  - Complete explicit rational-in-$n$ Gram matrices for BOTH `(U4)` and `(L4)` (double-checked against `workspace/certificate_exact.json` — ZERO transcription errors!).
  - Exact PSD proof via $LDL^T$ / rank-one positivity in $s = n - 4 \ge 0$, including the one-line elementary certificate `1600(400s^2 - 1534s + 2288) = (800s - 1534)^2 + 1307644` for the sole mixed-sign pivot in `L:A0_triv`.
  - Brief, clean **Formal Verification** section describing the Lean 4 (`v4.36.0` / Mathlib) formalization in strictly mathematical terms (NO `audit_lean.py`, NO SHA256 hashes, NO `TargetProp`, NO `hypotheses_nonvacuous`, NO LOC counts, NO agent/iteration telemetry!).
- If `pdflatex` / `xelatex` is installed on the machine, compile `paper/recht_re_m4.tex` to verify zero LaTeX errors (clean up aux files after or leave `.gitignore` covering them); if not installed, run a Python brace/environment/citation sanity check on the `.tex` and `.bib` files.

### 2. Bilingual Technical Articles (`articles/RechtRe4.md` and `articles/RechtRe4_zh.md`)
- `articles/RechtRe4.md`: Crisp, self-contained English mathematical exposition.
- `articles/RechtRe4_zh.md`: High-quality Chinese mathematical technical article explaining the problem background, why $m = 4$ was the critical threshold between $m \le 3$ (true) and $m = 5$ (false at $n = 5$), how the single $S_n$-symmetric rational-in-$n$ NC-SOS certificate + $LDL^T$ factorization works, how it relates to `arXiv:2610.04874` and `arXiv:2612.13728`, and how the Lean 4 formalization is structured.
- **STRICT ARTICLE HYGIENE (CLAUDE.md Invariant 8)**: Inside `articles/RechtRe4.md`, `articles/RechtRe4_zh.md`, and `paper/recht_re_m4.tex`, NEVER mention `audit_lean.py`, `--mode full`, `SHA256`, `TargetProp`, `hypotheses_nonvacuous`, `first Lean iteration`, `solution_loc`, or `共 N 行`!

### 3. Clean Repository `README.md`
- Write a crisp `README.md` at `D:\AutoMath\recht_re4\README.md` for `HABAI182/recht-re-m4`: overview of the theorem, exact module map of all 9 `.lean` files, reproduction steps (`lake build`, exact certificate checks), links to `paper/recht_re_m4.tex` and `articles/RechtRe4_zh.md`.

### 4. Mandatory Mechanical Gate (Lean + Article Hygiene!)
Run:
```powershell
$env:AUTOMATH_LEAN_MEMORY_MB = '4096'
D:\python\python.exe scripts\audit_lean.py --mode full --lean-root D:\AutoMath\recht_re4 --mod-name RechtRe4 --stmt-hash 8fdd6efbdf0f7f79e9a596b4536aed1b83b185560712e0c0f3cd7e1a4d935dd9 --articles-dir D:\AutoMath\recht_re4\articles --strict-lint --out-json workspace\audit_full_with_articles.json
```
Confirm `"passed": true`, `"errors": []`, `"lint_warnings": []`, `"article_hygiene_warnings": []`!

### 5. Write `workspace/step4_verdict.json`
```json
{
  "phase": "step4_paper_and_articles",
  "zhong_2610_04874_checked": true,
  "zhong_exact_scope": "...",
  "paper_tex_path": "paper/recht_re_m4.tex",
  "articles_paths": ["articles/RechtRe4.md", "articles/RechtRe4_zh.md"],
  "audit_with_articles_passed": true,
  "article_hygiene_warnings": 0,
  "latex_compiled": false,
  "summary": "..."
}
```
