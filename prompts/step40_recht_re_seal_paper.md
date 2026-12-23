# Step 40: Final Recht–Ré Seal — Update Unified Preprint, Two-Paper Split Plan, README & Full Hygiene Audit

## Context & Hard Constraints
- Workspace: `D:\AutoMath\recht_re4`.
- **DO NOT touch ANY of the 14 frozen Lean 4 modules** (`RechtRe4`, `RechtRe5`, `RechtRe5Upper`, `RechtReL7Core`, `RechtRe6`, `RechtRe7`, `RechtReP0Core`, `RechtRe8`, `UpperBoundFactor3`, `WeakVar77`, `WeakVarK2`, `WeakVarK2Sharp`+`LemmaK`, `WeakVarK2Pos`, `WeakVarSmallBand`, `WeakVarAllK`) or `AutoMath.lean`!
- **All Lean 4 targets for Recht–Ré are now 100% BUILT & FULL-AUDITED!**
- **Goal**: Seal `D:\AutoMath\recht_re4` cleanly so the user can directly review and publish to arXiv / Zenodo without further compute, freeing 100% of remaining Pro weekly quota for our new flagship `D:\AutoMath\fejes_toth`.

## Complete Verified Inventory to Reflect Accurately (Zero Hype, Sober Academic Tone!)

### A. First Recht–Ré Inequality (`bias-conj`): Exact Thresholds `m = 4, 5, 6, 7, 8` + General-`m` Factor-3 Bound (ALL in Lean 4!)
1. **`AutoMath/RechtRe4`**: $m = 4$, holds all $n \ge 4, d \ge 1$.
2. **`AutoMath/RechtRe5`** + **`AutoMath/RechtRe5Upper`**: $m = 5$, lower & two-sided iff $n \ge 6$ (fails $n = 5, d \ge 2$), upper iff $n \ge 5$ (`n_0^-(5) = n_0(5) = 6`, `n_0^+(5) = 5`).
3. **`AutoMath/RechtRe6`** (via `RechtReL7Core`): $m = 6$, `n_0^-(6) = n_0(6) = 8`, `n_0^+(6) = 7`.
4. **`AutoMath/RechtRe7`** (via `RechtReL7Core`): $m = 7$, `n_0^-(7) = n_0(7) = 11`, `n_0^+(7) = 9` (including the `(7, 8)` upper failure listed open in `[S1]`).
5. **`AutoMath/RechtRe8`** (via `RechtReP0Core`, 429 modules, uniform-in-$n$ `P0` certs without Zhong): $m = 8$, **`n_0^-(8) = n_0(8) = 14`** (answering `[S1]` open problem `"is n*(8) = 14?"`), **`n_0^+(8) = 11`** (upper failures at `n = 8, 9, 10` for `d >= 36, 45, 55`; lower failures at `n = 8..13` for `d >= n`).
6. **`AutoMath/UpperBoundFactor3`** (5 modules, 1,052 lines, 0 `decide`): For ALL $m \ge 7$, upper bound and inequality fail whenever $m \le n < 3/(1 - \cos(2\pi/m))$ and $d \ge n(n-1)/2$, hence $n_0^+(m) \ge \lceil 3/(1 - \cos(2\pi/m))\rceil > \frac{3}{2\pi^2} m^2$ (answering Open Problem 4 of `[S1]`).

### B. Second (Symmetrized) Recht–Ré Inequality (`weak-variance-conj`): Complete `k = 2` Classification + General `k >= 2` Disproofs (ALL Core Theorems in Lean 4!)
7. **`AutoMath/WeakVar77`**: fails over $\mathbb{R}$ at $(k, n) = (7, 7)$ for all $d \ge 7$ (rational witness).
8. **`AutoMath/WeakVarK2`** + **`AutoMath/WeakVarK2Sharp`** + **`LemmaK.lean`** + **`AutoMath/WeakVarK2Pos`**:
   - **Complete Lean 4 iff classification at $k = 2$**: `WeakVarHolds n 2 d` holds for ALL $2 \le n \le 38, d \ge 1$ (via two tiny pure-`Int` SDD certificates totaling 54 KB + Lean-formalized sharp Lemma K $\|P\|^2 \le \frac{\sqrt{n}+1}{2}\|T\|$), and for all $n \ge 2, d \ge 1 + n(n-1)$: **`WeakVarHolds n 2 d ↔ n ≤ 38`**!
   - Also keep our refereed Theorem C ($1 - \rho_n = \Theta(n^{-3/2})$ for $n \ge 8$, refereed in Step 17 — clearly labeled as proved & refereed, not separately formalized in Lean beyond `LemmaK.lean`).
9. **`AutoMath/WeakVarSmallBand`** (7 modules, exact `Z[sqrt(2)]` rows + analytic bound): De Sa simplex family proves `¬ WeakVarHolds n k d` for $k \le n \le d$ in three ranges:
   - `k >= 7, n <= 2k - 7` (`not_holds_half`),
   - `n >= 33, 5n <= 12k - 110` (`not_holds_slope`, approaching exact asymptotic slope $\gamma_* = 2\sqrt{2}/\ln((11+8\sqrt{2})/7) \approx 2.43979$),
   - `61 <= k <= 94, 9n + 84 <= 22k` (`not_holds_middle`).
10. **`AutoMath/WeakVarAllK`** (20 modules, zero `sorry`, zero `native_decide`): Combines `WeakVarSmallBand`, the 4-matrix `3x3` two-sign family, and the `1/i^2` tuned hop chain to prove:
    - **Corollary 1**: **For EVERY $k \ge 61$ and EVERY $n \ge k$ ($d \ge n$), `¬ WeakVarHolds n k d`** (and $d \ge 3$ suffices whenever $12k < 5n + 110$ for $k \ge 95$ or $22k < 9n + 84$ for $61 \le k \le 94$)!
    - **Corollary 2**: **For EVERY $k \ge 2$ and ALL $n, d \ge 2^{31k}$, `¬ WeakVarHolds n k d`**!
11. **Refereed Computer-Verified Additions (Clearly Labeled as Exact Python-Verified, Not in Lean)**:
    - $k = 3$: holds for $3 \le n \le 77$ (75 exact integer certificates, refereed in Step 34) and fails for all $n \ge 12888, d \ge 8176$;
    - Exact rational witnesses at $k = 3, 4, 5, 6$ (`workspace/s32_witness_k3..6.json`, refereed in Step 34).

## Concrete Deliverables
1. **Update `paper/recht_re_unified.tex` & `paper/recht-re.bib`**:
   - Integrate ALL new Lean 4 verified results (`RechtRe5Upper`, `RechtRe8`, `UpperBoundFactor3`, complete `k = 2` iff `n <= 38` + `LemmaK`, `WeakVarSmallBand`, `WeakVarAllK` Corollaries 1 & 2, and refereed `k = 3..6` additions),
   - Update the Master Lean 4 Verification Table with EVERY exact `Statement.lean` SHA256 (compute live from disk — zero hand-copied hashes!), exact module count, and exact axiom list `{Classical.choice, Quot.sound, propext}`,
   - Maintain 100% honest priority attribution (`[S1]`–`[S10]`, Zhong `arXiv:2610.04874`, Eriksson Dec 2026 working papers) and sober academic tone (zero hype words!).
   - If `pdflatex` / `latexmk` is installed, compile `paper/recht_re_unified.tex` cleanly to verify zero LaTeX errors/undefined references!
2. **Create `paper/SPLIT_PLAN.md`**:
   - Concise, actionable two-paper split plan if the author chooses to submit two separate manuscripts rather than one unified monograph:
     - **Paper I (Pure Mathematics & Phase Transitions — `math.FA` / `math.OC`)**: Complete `k = 2` iff classification (`n <= 38`), exact $\Theta(n^{-3/2})$ rate & sharp Lemma K, general-$k \ge 61$ total failure + single-exponential $2^{31k}$ all-$k \ge 2$ failure, exact asymptotic De Sa slope $\gamma_*$, factor-3 upper-side lower bound $\frac{3}{2\pi^2} m^2$, and exact `m = 8` thresholds.
     - **Paper II (Computational Algebra & Zero-Trust Lean 4 Formalization — `cs.LO` / `math.OC`)**: Pure-`Int` lower-triangular dyadic SDD kernel verification architecture (`RechtReL7Core`, `RechtReP0Core`, `WeakVarK2Pos` 54 KB unified certs, `WeakVarSmallBand` exact `Z[sqrt(2)]`, `WeakVarAllK` zero-`Rat` `decide +kernel`), kernel replay, and reproducibility artifact for all 14 Lean 4 modules.
3. **Update `README.md` and `articles/RechtRe_unified_zh.md`**:
   - Sync both cleanly with all 14 verified Lean 4 modules (sober, accurate, matching every SHA256 and exact threshold; keep `README.md` 100% pure English!).
4. **Update & Run `src/check_unified_paper.py`**:
   - Verify EVERY SHA256, theorem name, citation, and article hygiene check passes (`exit 0`, 0 warnings)!
5. **Report**:
   - Write concise sealing summary to `workspace/step40_seal_report.md` and `workspace/step40_verdict.json`. Do NOT `git commit` or `git push` (orchestrator will verify and push the final sealed commit!).
