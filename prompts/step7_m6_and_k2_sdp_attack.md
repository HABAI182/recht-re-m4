# Step 7: Dual World-First `clarabel` NC-SOS Attack — Recht–Ré `m = 6` Exact Threshold `n_0(6)` AND `weak-variance-conj` (`k = 2`, all `n >= 3`)

You are working in `D:\AutoMath\recht_re4` with Python `D:\python\python.exe`, `clarabel` installed in `D:\AutoMath\recht_re4\workspace\pylibs` (add `sys.path.insert(0, r"D:\AutoMath\recht_re4\workspace\pylibs")`!), `sympy`, `numpy`, `scipy`, and RTX 5060 GPU (`torch` with `cuda:0`).

**STRICT ISOLATION**:
- **DO NOT** modify anything inside `AutoMath/RechtRe4/` or `AutoMath/RechtRe5/` (both are frozen, kernel-verified, and pushed).
- **DO NOT** write any files to `C:`. Keep all scripts in `D:\AutoMath\recht_re4\src\` and outputs in `D:\AutoMath\recht_re4\workspace\`.

---

## Context & Required Reading (Read First!)
1. `D:\AutoMath\recht_re4\workspace\duet_m6_ncsos_report.md` — Complete $S_n$-reduced L6 & L7 `clarabel` SDP blueprint for **Recht–Ré First Inequality $m = 6$** (both lower side `W >= -I` and upper side `W <= I`, plus the exact De Sa disproofs at `(6,6)` and `(6,7)` and the 5 sanity checks + $\mathbb{Z}_n$-circulant probe at `(6,8)`).
2. `D:\AutoMath\recht_re4\workspace\duet_weak_var_k2_report2.md` — Complete Level-3 $S_n$-reduced `clarabel` SDP blueprint for **Recht–Ré Second Inequality (`weak-variance-conj`) at $k = 2$** (`sigma_0` blocks `9, 14, 7, 7, 1, 2, 1`, `A_a`-localizer `8, 6, 1, 1`, `(1-T)`-localizer `2, 1`).
3. `D:\AutoMath\recht_re4\src\orbit_sdp.py` and `D:\AutoMath\recht_re4\src\m5_cert.py` — Our proven $S_n$-symmetric NC-SOS machinery from $m = 4, 5$.

**Priority Context (Dec 22, 2026)**:
- Lluis Eriksson has already claimed the $m = 6$ **UPPER** side (`W <= I` for `n >= 7`, fails at `n = 6`), but **NOBODY has proved the $m = 6$ LOWER side (`W >= -I`) or the exact two-sided threshold `n_0(6)`!** (Zhong `arXiv:2610.04874` only gives `n >= 18` for `m = 6`.)
- **NOBODY has proved `weak-variance-conj` at $k = 2$ for all $n \ge 3$**, and nobody has published a counterexample smaller than De Sa's `(10, 10)` (we already found exact $\mathbb{Q}(\sqrt{2})$ counterexamples at `(7, 7)` and `(8, 9)`!).

---

## Mission 1 (PRIORITY #1 — WORLD-FIRST RACE): `m = 6` Lower & Upper Threshold `n_0(6)`

1. **Quick Circulant / Structured Counterexample Check at `(6, 8)`** (`src/m6_n8_circulant_probe.py`, <= 60s):
   - Follow `duet_m6_ncsos_report.md` §2.3: search $\mathbb{Z}_8$-circulant rank-1 / rank-2 / low-dimensional witnesses (plus GPU multi-start if helpful) to check whether `||W_{6,8}||` can EVER exceed `1.0`. Also verify in exact `Fraction` arithmetic our `(6, 6)` (`176/125`) and `(6, 7)` (`235/216`) exact witnesses!
2. **Implement $S_n$-Reduced NC-SOS SDP (`src/m6_orbit_sdp.py`)** following `duet_m6_ncsos_report.md` §3.1–3.4:
   - Implement **L6** (order-$\le 6$ moments, basis size 41) AND **L7** (order-$\le 7$ moments, using the $S_n$-isotypic block decomposition from §3.2–3.3 — largest block `28×28`!).
   - **MANDATORY**: Run ALL sanity checks from §3.4 first (identity moment = 1, symmetric trace relations, De Sa exact vector feasibility at `(6,6)` giving $\ge 176/125$ and at `(6,7)` giving $\ge 235/216$, and exact reproduction of known `m = 4, 5` values!).
   - Solve BOTH **lower side** (`sup_L (-L(W_6))`, i.e., proving `W_6 >= -I`) AND **upper side** (`sup_L (+L(W_6))`, i.e., proving `W_6 <= I`) at:
     `n = 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 25, 100`.
   - Record primal & dual objectives, solver status, complementarity gap, and runtime in a clean table!
3. **CRITICAL BRANCHING — GO ALL THE WAY TO EXACT RATIONAL CERTIFICATES IF SDP < 1!**
   - **Case A: Lower side SDP gives `< 1.0` at `n = 8` (confirming exact two-sided threshold `n_0(6) = 8`!!)** (and upper side `< 1.0` at `n = 7`!):
     - First check **both** L6 and L7: at what smallest `n` does **L6** already give `< 1.0`? At what smallest `n` does **L7** give `< 1.0`?
     - **Immediate Target 1 (Uniform Rational Certificate for ALL `n >= n_0`)**: Just like we did for $m = 4$ and $m = 5$, test whether the dual Gram matrices can be interpolated as a **SINGLE rational function of `n`** (in `s = n - 8` for lower, `s = n - 7` for upper, or split into `n = 8..N_cut` + uniform `n >= N_cut` if degree is cleaner — remember Zhong already proves `n >= 18`, OR even better if we get a single uniform rational-in-`n` certificate for ALL `n >= 8` without even needing Zhong!!).
     - **Immediate Target 2 (Exact Rational Finite-`n` Certificates)**: If uniform interpolation is tricky at `n = 8`, IMMEDIATELY extract and verify in **exact `Fraction` / `sympy` arithmetic** exact rational $LDL^T$ certificates for **`n = 8, 9, ..., 17`** (lower side) AND **`n = 7, 8, ..., 17`** (upper side)! Verify ZERO residual on every single $S_n$-orbit monomial and strict positivity of every $LDL^T$ pivot!
   - **Case B: Lower side L7 gives `> 1.0` at `n = 8`**:
     - Check whether `n = 8` moment matrix is flat (extract a real finite-dim counterexample at `(6, 8)`!) OR if L7 gives `< 1.0` starting at `n = 9` (in which case immediately certify `n = 9..17` and diagnose whether `n = 8` needs L8 or has a counterexample!).

---

## Mission 2 (WORLD-FIRST, ZERO COMPETITION): `weak-variance-conj` at `k = 2` (ALL `n >= 3`) + Exact `(7, 7)` & `(8, 9)` Witnesses

1. **Implement Exact Level-3 $S_n$-Reduced SDP (`src/wv_k2_sdp.py`)** following `duet_weak_var_k2_report2.md`:
   - Build the exact $S_n$-isotypic blocks: $\sigma_0$ (`9, 14, 7, 7, 1, 2, 1`), $A_a$-localizer (`8, 6, 1, 1`), $(1-T)$-localizer (`2, 1`), with exact operator relation `A_a >= 0`, `sum A_a = T <= I`, `0 <= T <= I`.
   - Verify all sanity checks (e.g., evaluate on concrete rank-1 & rank-2 PSD families where exact value is known, confirm `T = I` / commuting case hits `1 - 1/n`!).
   - Solve `sup_L L(W_2)` (where `W_2` is the `k = 2` weak-variance expression normalized so the conjecture says `<= 1 - 1/n`, or equivalently `0 <= (1 - 1/n) I - ...` — double-check exact normalization against `duet_weak_var_k2_report2.md` AND Recht–Ré `arXiv:1202.4184` Eq. (1.3)/(1.4)!) at:
     `n = 3, 4, 5, 6, 8, 10, 20, 100`.
   - **If Level-3 hits exact `1 - 1/n` (to `< 1e-7`)**:
     - Immediately test rounding to an **EXACT rational $LDL^T$ certificate** at `n = 3` and `n = 4`, AND test a **SINGLE parametric rational-in-`n` certificate for ALL `n >= 3`**!
     - Verify every monomial residual = `0` and every $LDL^T$ pivot $\ge 0$ in exact `sympy` / `Fraction` arithmetic!
2. **Exact Standalone Verifier for `(7, 7)` and `(8, 9)` Counterexamples (`src/wv_exact_witnesses.py`)**:
   - Explicitly construct the exact `7×7` (at `k=7, n=7`) and `9×9` (at `k=8, n=9`) PSD matrices over $\mathbb{Q}(\sqrt{2})$ (or check if an even simpler pure-$\mathbb{Q}$ witness exists by rationalizing $\sqrt{2} \approx 17/12$ or `99/70` — huge win for Lean 4 if pure $\mathbb{Q}$ works!!), verify `A_i >= 0`, `||sum A_i / n||_op <= 1`, and exact strict violation of `weak-variance-conj`!

---

## Deliverables Required Before Finishing
Write BOTH:
1. `D:\AutoMath\recht_re4\workspace\step7_verdict.json` — Structured JSON containing:
   - `m6_status`: exact SDP values (L6 & L7, lower & upper) for `n = 6..18, 100`, exact `n_0(6)` determination, whether exact rational certificates were verified (and for which `n` / whether uniform in `n`), exact residual & pivot checks.
   - `wv_k2_status`: exact Level-3 SDP values for `n = 3..100`, whether exact rational certificate (finite or uniform in `n`) was verified, exact `(7,7)` & `(8,9)` witness verification (including whether pure-$\mathbb{Q}$ witness succeeded!).
   - `recommended_next_lean_target`: which theorem is immediately ready for 2-round hostile referee + Lean 4 formalization!
2. `D:\AutoMath\recht_re4\workspace\step7_blueprint.md` — Concise, exact mathematical summary of all verified results, block dimensions, exact certificate files saved under `workspace/`, and exact next steps.

Execute cleanly, verify EVERYTHING with exact arithmetic (never trust floats alone), and report concisely.
