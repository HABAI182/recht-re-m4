# Step 27: Unifying & Compacting the `k = 2` Positive Proof (`n = 3..38`) for Minimal-Patch Elegance & Lean 4 Readiness

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\recht_re4`.
- **PARALLEL SAFETY (CRITICAL)**: Other workers are running simultaneously (`step25` referee, `step26` Lean build, `step28` m=8 prep).
  - You own ONLY `src/s27_*`, `workspace/s27_*`, `workspace/step27_*`.
  - **DO NOT run `lake` or touch any `.lean` files or `AutoMath/`!** Pure Python / math / numerical / exact rational work only.
  - Cap NumPy / SciPy / Clarabel / SCS threads to `6` (`OMP_NUM_THREADS=6`, `OPENBLAS_NUM_THREADS=6`, `MKL_NUM_THREADS=6`) so sibling workers have plenty of CPU/RAM.

## Objective
We now know `weak-variance-conj` at $k = 2$ holds for all PSD $n$-tuples in every dimension **if and only if $n \le 38$**.
Currently, the positive proof (`n = 3..38`) uses 36 separate per-$n$ JSON certificates (`n = 3..28` Level 3, `n = 29..37` Level 3 + Lemma K, `n = 38` Level 4 + Lemma K).
Our user specifically asked us to push toward a **clean, unified, minimal-patch proof and Lean 4 formalization** ("把 k=2 对所有 n>=2 的完整充要分类打磨成尽量简洁优雅的统一证明与 Lean 4 形式化（零缺口、少补丁）").

## Research & Computation Tasks (Explore in Order)
1. **Task 1 — Single Uniform-in-$n$ Certificate for `3 <= n <= 28` (No Lemma K!)**:
   - Inspect existing Level-3 certificates (`workspace/wv_k2_cert_n*.json` and `src/s24_k2_cert38.py` / `src/s24_k2_l4.py`).
   - Test whether **ONE single polynomial-in-$n$ (or Bernstein-on-`[3, 28]`) exact rational Level-3 certificate** proves `W <= (1 - 1/n) T` simultaneously for ALL `3 <= n <= 28` (eliminating 26 separate certificates in one stroke!).
   - If a single certificate on `[3, 28]` works, find the cleanest, smallest-degree, exact **dyadic-integer (`Int` + `2^k` denominator) SDD** representation (matching `RechtReL7Core/SDD.lean` so Lean can verify it with `decide +kernel` and ZERO `Rat`!).
   - If `[3, 28]` needs 2 intervals (e.g., `[3, 12]` and `[13, 28]`), find the minimum number of intervals and prove exact positivity on each!

2. **Task 2 — Uniform-in-$n$ Certificate for `29 <= n <= 38` (or EVEN `3 <= n <= 38` ALL AT ONCE!)**:
   - First test whether the Level-4 + Lemma K structure from `workspace/s24_k2_cert_n38.json` (which worked strictly at `n = 38`!) actually works **simultaneously across ALL `29 <= n <= 38`** (or even **`3 <= n <= 38`**!) via a single polynomial-in-$n$ (or 2-regime) certificate!
   - Even better: check whether the rational cut parameter $c(n)$ can be a clean rational upper bound on $\sqrt{(\sqrt{n}+1)/2}$ valid across `[29, 38]` (e.g., linear/quadratic in $n$, or a single constant $c = 189267193/10^8$! WAIT A SECOND: for ALL $n \le 38$, $\sqrt{(\sqrt{n}+1)/2} \le \sqrt{(\sqrt{38}+1)/2} < c_{38} = 189267193/10^8$!! So the SINGLE constant cut $P \le c_{38} n I$ is VALID FOR EVERY $n \le 38$!! Test immediately if `n(n-1) - W` with this SINGLE constant $c_{38}$ admits a SINGLE polynomial-in-$n$ Level-4 certificate covering ALL `29 <= n <= 38` — or ALL `3 <= n <= 38`!!).
   - That would collapse 36 separate certificates into **ONE (or TWO) uniform-in-$n$ certificates** for the ENTIRE positive range `3 <= n <= 38`!!

3. **Task 3 — Exact Dyadic-`Int` SDD Sparsification & Independent Verification**:
   - Whatever the cleanest unified representation turns out to be (1 cert for `3..38`, or 2 certs: `3..28` Level-3 + `29..38` Level-4+Lemma K, or minimal split):
     - Round all kernel blocks to exact **dyadic-integer lower-triangular SDD** (`M = L * D * L^T` or `B * B^T` in pure `Int` / dyadic `Int`) with ZERO residual on ALL word patterns (exact `Fraction`/`Int` identity!),
     - Check how compact the certificate is (total nonzero integers, max block size, estimated Lean 4 compile time with `decide +kernel`),
     - Run a standalone exact verification script `src/s27_k2_unified_pos_verify.py` (stdlib only, zero solver imports) proving every integer `n` in `3..38` (or exact Bernstein/polynomial positivity on the full range) passes with zero residual!

## Deliverables
1. `src/s27_*.py` scripts (including standalone exact verifier `src/s27_k2_unified_pos_verify.py`, exit 0)
2. Unified exact certificate JSON(s) in `workspace/s27_k2_unified_pos_*.json`
3. Concise, factual report `workspace/step27_report.md` and `workspace/step27_verdict.json` detailing:
   - Exact regime count achieved (ideally 1 or 2 vs 36 previously!),
   - Max block sizes, total `Int` entries, and concrete Lean 4 formalization blueprint (`AutoMath/WeakVarK2Pos/`) for the next build cycle.
   - Do NOT touch `.lean` files or run `git commit`/`git push`.
