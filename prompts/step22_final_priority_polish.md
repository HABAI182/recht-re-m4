# Step 22: Final Surgical Citation & Priority Polish (`paper/recht_re_unified.tex`, `paper/recht-re.bib`, `articles/RechtRe_unified_zh.md`, `README.md`)

You are working in `D:\AutoMath\recht_re4`. This is a **fast, surgical citation & priority update** incorporating our final web-verified priority audit (`D:\AutoMath\recht_re4\workspace\duet_final_priority_check_report.md`, December 22, 2026).

**STRICT RULES**:
1. **DO NOT** touch ANY file under `AutoMath/`!
2. Keep edits minimal, surgical, and completely faithful to `workspace/duet_final_priority_check_report.md`.

## Exact Edits Required
1. **`paper/recht-re.bib`**:
   - Add exact entries for:
     - `[S1]` Eriksson working paper `ARR-2026-361KBXV4HJ99VSD5` (dated Dec 8, deposited Dec 9, 2026; repo `lluiseriksson/recht-re-degree-6-7-upper-refutation`),
     - `[S2]` Eriksson working paper `ARR-2026-00KMYD0W1K9MWAVD` (Dec 8, 2026, $n \ge \csc^2(\pi/(2m))$),
     - `[S7]` `lowrank/noncommutative-amgm-lean` (Nov 17, 2026, Lean formalization of Zhong),
     - `[S10]` Albar, Junge and Zhao (`arXiv:1803.02435`, Mar 2018),
     - `[S11]` Lean4Human (`L4H-20261211-202305-0BBF-RechtReQuadraticMatrixProductMean`, Dec 11, 2026).
   - Update Zhong (`arXiv:2610.04874` v2, Nov 17, 2026) to include journal publication details: *Frontiers in Applied Mathematics* 2 (2026), 25–48, `doi:10.3934/fam.2026008`.
2. **`paper/recht_re_unified.tex`**:
   - Update Table 2 (Credit Table) and corresponding paragraphs in Sections 1, 5, 6, 7, 8 to reflect `[S1]`, `[S2]`, `[S7]`, `[S10]`, `[S11]` accurately (describing AIRR entries as unscreened working papers):
     - Credit `[S1]` for earlier claims of $n_0^-(6)=8$, $n_0^-(7)=11$, $n_0^-(8)\ge 14$ (and `(7,10)` value `-1859375/1769472`), upper bounds at `(6, n>=7)` and `(7, n>=9)`, and the general lower bound $n_0^-(m) \ge \lceil 1/(1-\cos(\pi/m))\rceil$; note the method difference (our uniform-in-$n$ certificates without Zhong + Mathlib `L2Operator` Lean 4 formalizations, vs `[S1]`'s 65 per-$n$ Python certificates relying on Zhong).
     - Clearly state what remains new to our knowledge (as of December 22, 2026):
       1. Exact $m = 8$ thresholds $n_0(8) = n_0^-(8) = 14$ (answering `[S1]`'s open question `"is n*(8) = 14?"`) and $n_0^+(8) = 11$, with upper failures at `(8, 9)` and `(8, 10)` and uniform certificates for $n \ge 14$ / $n \ge 11$;
       2. Upper failure at `(7, 8)` settling $n_0^+(7) = 9$ (listed as open in `[S1]`, formalized in Lean 4);
       3. Factor-3 upper-side lower bound $n_0^+(m) \ge \lceil 3/(1 - \cos(2\pi/m))\rceil > \frac{3}{2\pi^2} m^2$ (improving from $m \ge 8$ over prior bounds and answering Open Problem 4 of `[S1]` in the negative);
       4. All symmetrized inequality (`weak-variance-conj`) results: $k = 2$ disproof for $n \ge 50$ (`AutoMath/WeakVarK2` Lean 4 for all $n \ge 52$), exact rate $\Theta(n^{-3/2})$, sharp $\kappa_n = (\sqrt{n}+1)/2$, certificates for $3 \le n \le 37$, and rational failures at $(7,7)$ (`AutoMath/WeakVar77` Lean 4), $(8,8)$, $(8,9)$ (noting `[S10]` Albar–Junge–Zhao as a related degree-3 inequality comparing with the power of the mean).
3. **`articles/RechtRe_unified_zh.md` & `README.md`**:
   - Sync the exact same honest priority attribution (citing `[S1]`, `[S2]`, `[S7]`, `[S10]`, and Zhong's published journal reference) cleanly in both files.
4. **Re-run checks**:
   - Run `D:\python\python.exe src\check_unified_paper.py` (must exit `0` with 0 failures!),
   - Run article hygiene check on `articles/RechtRe_unified_zh.md` (must have 0 warnings!),
   - Confirm `git status --short AutoMath/` is empty!
