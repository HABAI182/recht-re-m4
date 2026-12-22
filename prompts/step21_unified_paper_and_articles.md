# Step 21: Finalize Unified arXiv LaTeX Paper (`paper/recht_re_unified.tex`), Chinese Technical Article (`articles/RechtRe_unified_zh.md`), `README.md`, and Run Full Audits

You are working in `D:\AutoMath\recht_re4` with Python `D:\python\python.exe` and Lean 4 (`v4.36.0` + Mathlib `v4.36.0`).

**STRICT ISOLATION & INTEGRITY RULES**:
1. **DO NOT** touch or modify ANY file under `AutoMath/` (`RechtRe4`, `RechtRe5`, `RechtRe6`, `RechtRe7`, `RechtReL7Core`, `WeakVar77`, `WeakVarK2` are ALL frozen and audited!).
2. **DO NOT** modify `paper/recht_re_m4.tex` or `articles/RechtRe4.md` / `articles/RechtRe4_zh.md` (keep the earlier $m = 4$ standalone deliverables intact; write the updated unified versions cleanly in `paper/recht_re_unified.tex`, `paper/recht-re.bib`, `articles/RechtRe_unified_zh.md`, and `README.md`).
3. **ZERO OVERCLAIMING / 100% HONEST ATTRIBUTION**:
   - NEVER use hype words ("world-first", "breakthrough", "historic", etc.). Use restrained mathematical prose ("to our knowledge as of December 22, 2026").
   - Clearly distinguish what is **kernel-verified in Lean 4 + Mathlib `Matrix.Norms.L2Operator`** (`RechtRe4`, `RechtRe5`, `RechtRe6`, `RechtRe7`, `WeakVar77`, `WeakVarK2`) vs what is **verified in exact rational arithmetic by two independent zero-import scripts** (`W_{5,5} <= I`, `m = 8` exact thresholds `n_0^-(8) = 14` & `n_0^+(8) = 11`, `k = 2` for `3 <= n <= 37` and `n = 50, 51` and rank-1 `n = 2056`, and `(8,8)/(8,9)` symmetrized witnesses).
   - Credit prior/concurrent work accurately: Recht–Ré (2012), Israel–Krahmer–Ward (2016), Zhang (2018), Lai–Lim (2020), De Sa (2020), Zhong (`arXiv:2610.04874`, Thm 1.1, Thm 1.2, Thm 3.5, AND §1.1 for the one-parameter $2/\pi^2$ family!), Liu (`arXiv:2611.07649`, expected-norm inequality), Zhao (`arXiv:2612.13728`), and Lluis Eriksson (`lluiseriksson/recht-re-m4-m5-lean4`, `recht-re-upper-threshold-m6-bargmann-galois-fourier` — crediting identity padding, `(7,7)` `437/360`, and the $\frac{1}{2}\csc^2(\pi/m)$ upper bound).

---

## Required Tasks

### 1. Update `paper/recht_re_unified.tex` and `paper/recht-re.bib`
Read the existing `paper/recht_re_unified.tex` (Channel 15 draft), `workspace/step15_rechtre7_verdict.json`, `workspace/s16_referee_report.md`, `workspace/step18_verdict.json`, and `workspace/m8_referee_r2_report.md`!
Update `paper/recht_re_unified.tex` thoroughly so that EVERY verified result is cleanly integrated and ZERO mathematical `\fillin{...}` remains:
1. **Title & Abstract**: Update title to cover products of **at most eight matrices** (and symmetrized inequality phase transition at $k = 2$), flip `\mSevenLeantrue` (since `AutoMath/RechtRe7` is now kernel-verified!), and clearly state which results are in Lean 4 (`m = 4, 5, 6, 7`, `WeakVar77`, `WeakVarK2` for all $n \ge 52$) vs exact rational arithmetic (`n_0^+(5) = 5`, `m = 8`, `k = 2` for $3 \le n \le 37$ and $n = 50, 51$).
2. **Table 1 (Phase Diagram) & Table 2 (Credit Table)**:
   - $m = 5$: update `n_0^+(5)` from `"5 or 6"` to **`5`** (citing our exact rational certificate `m5_n5_upper_cert.json`, noting $n \ge 6$ is in Lean and $n = 5$ is exact $\mathbb{Q}$).
   - $m = 7$: update Lean status to **kernel-verified** (`AutoMath/RechtRe7`, 173 modules, exact rational upper witness at `(7, 8)` in $d = 9$, ratio `744640688957861019013/734832000000000000000` with sum `2400 I`, plus the $S^{(n-2,2)}$ `122432/109375` witness in $d = 28$!).
   - **$m = 8$**: replace `∈ [14, 32]` with **EXACT `n_0^-(8) = n_0(8) = 14` and `n_0^+(8) = 11`**, lower fails at `8..13`, upper fails at `8, 9, 10` (add Theorem for $m = 8$ and concise proof section describing the pruned-L9 `P0` uniform rational certificates `m8_p0_uniform_cert_{L,U}.json`, 1,795 entries, 24 blocks, zero residual on all 26,443 patterns of length $\le 9$, no Zhong dependency, independently verified by two separate scripts!).
   - **Fill in ALL math `\fillin{...}` items**:
     - `(7, 8)` upper witness exact numbers (`m7_witness_upper_n8_unital.json` and $S^{(n-2,2)}$ `122432/109375`),
     - `(8, 8)` and `(8, 9)` symmetrized witness `(g, q)` parameters (`(5/7, 4/15)` and `(17/24, 1/4)` from `workspace/step7_blueprint.md`),
     - Also note `RechtRe5` Lean uses our exact $2\times 2$ witness summing to `46 I`, while Section 4.2 gives the hand-checkable `-78624/78125` witness (verify `-78624/78125` in Python once too just to be 100% certain!).
     - Only keep clean author/affiliation/email/repo-DOI placeholders (clearly labeled in a single preamble block).
3. **Section 6 (Finite-$m$ Bounds)**:
   - Keep the sharpened lower bound $n_0^-(m) \ge \lceil 1/(1 - \cos(\pi/m))\rceil > 2m^2/\pi^2$ ($m \ge 5$, crediting Zhong §1.1 for the family & constant).
   - Add the **new $S^{(n-2,2)}$ upper-side family & theorem** (refereed in Step 17!):
     For $m \ge 7$ and $m \le n < 3/(1 - \cos(2\pi/m))$, $W_{m,n} \preceq I$ fails, giving $n_0^+(m) \ge \lceil 3/(1 - \cos(2\pi/m))\rceil > \frac{3}{2\pi^2} m^2$ (crediting Eriksson for the earlier $\frac{1}{2}\csc^2(\pi/m)$ bound from $\ell = 2$).
4. **Section 7 (Symmetrized Inequality)**:
   - Update Theorem on $k = 2$ to the full **phase transition + exact rate**:
     - Holds for $2 \le n \le 37$ (exact Level-3 certificates for $3 \le n \le 28$, and Level-3 + sharp Lemma K $\kappa_n = (\sqrt{n}+1)/2$ for $29 \le n \le 37$ — include the complete, clean 5-step proof of sharp Lemma K!).
     - Fails for all $n \ge 50$ (exact rational witnesses at $n = 50, 51$, and uniform family for all $n \ge 52, d \ge n - 1$ formalized in `AutoMath/WeakVarK2`, plus rank-1 failure at $n = 2056$).
     - Open window: $38 \le n \le 49$.
     - Include **Theorem C** ($1 - \rho_n = \Theta(n^{-3/2})$: $2/(n(\sqrt{n}+1)) \le 1 - \rho_n \le 516 n^{-3/2}$ for $n \ge 8$, incorporating BOTH Step 17 referee repairs `r >= 2` and the small `|P ψ|` case!).
     - Note Theorem B and the refutation of Conjecture S briefly as remarks.
5. **Section 8 (Formal Verification in Lean 4)**:
   - Provide an exact table of ALL SIX audited Lean 4 modules (`RechtRe4`, `RechtRe5`, `RechtRe6`, `RechtRe7`, `WeakVar77`, `WeakVarK2` + shared `RechtReL7Core`) with exact module counts, frozen `Statement.lean` SHA256 prefixes, toolchain `v4.36.0`, Mathlib `Matrix.Norms.L2Operator`, and exact axioms `{Classical.choice, Quot.sound, propext}`.

### 2. Automated Verification of the Paper & BibTeX
- Write/run a verification script `src/check_unified_paper.py` checking:
  - Every `\cite{...}` key exists in `paper/recht-re.bib` (and no uncited garbage),
  - Every `\ref{...}` / `\eqref{...}` target exists as a `\label{...}`,
  - Balanced braces & environments, ZERO leftover math `\fillin`,
  - Exact arithmetic re-check of every concrete rational fraction printed in `paper/recht_re_unified.tex` (including `-78624/78125`, all Table 3 & Table 4 values, `65/64`, `222973/156250`, `30926416/26796875`, `(7,7)/(8,8)/(8,9)` ratios, and `WeakVarK2` `n = 52` / `n = 100`!).
- If `pdflatex` or `xelatex` is installed on the machine, test-compile `paper/recht_re_unified.tex` cleanly (zero undefined references, zero LaTeX errors)!

### 3. Write Concise Chinese Technical Article (`articles/RechtRe_unified_zh.md`) & Update `README.md`
- Write `D:\AutoMath\recht_re4\articles\RechtRe_unified_zh.md` in calm, restrained, rigorous Chinese mathematical exposition summarizing all verified results (`m = 4..8` exact thresholds, $S^{(n-2,2)}$ upper bound, `weak-variance-conj` `(7,7)/(8,8)/(8,9)` and `k = 2` phase transition + $\Theta(n^{-3/2})$ rate, and the 6 Lean 4 Mathlib formalizations + honest literature attribution).
  - Strictly obey article hygiene (no hype words, no internal script/workspace jargon, no unverified claims!).
- Update `D:\AutoMath\recht_re4\README.md` with a clean table of all 6 Lean 4 targets, reproduction commands (`lake build`, `audit_lean.py`, and exact rational verifiers for `m = 8`, `W_{5,5}`, `k = 2`).
- Run `D:\python\python.exe scripts\audit_lean.py --mode full --strict-lint --lean-root D:\AutoMath\recht_re4 --mod-name RechtRe7 --stmt-hash <m7_hash> --articles-dir D:\AutoMath\recht_re4\articles --out-json workspace\step21_articles_audit.json` (with `AUTOMATH_LEAN_MEMORY_MB=4096`) to verify `article_hygiene_warnings: []`!

### 4. Deliverable Summary
Write `workspace/step21_verdict.json` summarizing:
- `paper_checks` (citations, labels, exact number verification, LaTeX compile status if available),
- `article_hygiene_warnings` (must be `[]`),
- `frozen_lean_modules_untouched` (confirm `git status --short AutoMath/` is empty!).
