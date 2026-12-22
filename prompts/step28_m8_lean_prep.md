# Step 28: Pure-Python Exact Dyadic-`Int` SDD Export & Lean 4 Codegen Prep for `AutoMath/RechtRe8`

## Context & Strict Ownership Rules (Parallel Execution Active!)
- Workspace: `D:\AutoMath\recht_re4`.
- **PARALLEL SAFETY (CRITICAL)**: Other workers are running simultaneously (`step25` referee, `step26` Lean build of `WeakVarK2Sharp`, `step27` `k=2` positive unification).
  - You own ONLY `src/s28_*`, `workspace/s28_*`, `workspace/step28_*`.
  - **DO NOT run `lake` or touch any `.lean` files inside `AutoMath/`!** Stage any generated `.lean` drafts cleanly under `workspace/s28_m8_lean_staging/` so there is ZERO conflict with `step26`'s `lake build`.
  - Cap NumPy/SciPy threads to `4` (`OMP_NUM_THREADS=4`, `OPENBLAS_NUM_THREADS=4`).

## Objective
We already have 2-round independently refereed exact rational certificates for the **first Recht–Ré inequality at $m = 8$** (`n_0^-(8) = n_0(8) = 14`, `n_0^+(8) = 11`):
- `workspace/m8_p0_uniform_cert_L.json` (uniform-in-$n$ `P0` lower certificate for all `n >= 14`, injective words of length `<= 4`, 24 blocks, max block `30`, NO Zhong theorem)
- `workspace/m8_p0_uniform_cert_U.json` (uniform-in-$n$ `P0` upper certificate for all `n >= 11`, split at `n = 11..14` + `s = n - 15`)
- `workspace/m8_rational_witnesses.json` (all 9 rational counterexamples: lower `n = 8..13`, upper `n = 8, 9, 10`)
- Refereed in `workspace/m8_referee_r1_report.md` (125/125 PASS) & `workspace/m8_referee_r2_report.md` (347/347 PASS).

Our goal in Step 28 is to do **100% of the heavy Python algebraic/SDD/witness conversion and Lean 4 architecture preparation** so that immediately after `WeakVarK2Sharp` finishes, `AutoMath/RechtRe8` can drop straight into `lake build` and compile fast!

## Tasks
1. **Audit Existing `RechtReL7Core` + `RechtRe6` + `RechtRe7` Lean 4 Architecture**:
   - Read `AutoMath/RechtReL7Core/` (`SDD.lean`, `L7Bridge.lean`, `Count.lean`, `RGS.lean`, `ZPoly.lean`) and `src/m7_*` (or whichever generator built `RechtRe7`) to understand the exact zero-representation-theory, pure-`Int` lower-triangular dyadic SDD + Frame (Gram) identity pattern that compiled `RechtRe7` in minutes with zero `Rat` and zero `native_decide`.
   - Identify the exact minimal extension `RechtReP0Core` needed for `m = 8` (length-9 words, injective basis of length `<= 4`, 24 blocks, max block size `30`, `Int` SDD check).
2. **Convert `m8_p0_uniform_cert_L.json` & `m8_p0_uniform_cert_U.json` to Exact Pure-`Int` Dyadic SDD + Frame Coefficients**:
   - Write `src/s28_m8_int_sdd_export.py` to convert BOTH `L` (`s = n - 14`) and `U` (`n = 11..14` + `s = n - 15`) certificates into exact **pure-`Int` lower-triangular dyadic SDD factors** (`L_int`, `D_int`, `shift` or exact `Int` Gram factors) and exact `Int` polynomial word-pattern identity data, with **ZERO residual** on all 26,443 word patterns of length $\le 9$!
   - Check the exact bit-widths of all integers (confirm they are small enough for fast `decide +kernel` in Lean 4, just like `RechtRe7`!).
   - Verify ALL 9 rational counterexample witnesses in `workspace/m8_rational_witnesses.json` (lower `n = 8..13`, upper `n = 8, 9, 10`) are square-root-free pure-`Int` scaled matrices ready for direct Lean 4 verification (check exact integer dimensions, integer matrix entries, and exact strict inequality margins).
3. **Generate Clean Staged Lean 4 Blueprint & Generator (`src/s28_m8_gen_lean.py`)**:
   - Write `src/s28_m8_gen_lean.py` that can generate the complete `AutoMath/RechtRe8/` + `AutoMath/RechtReP0Core/` module tree (with `Statement.lean` matching `RechtRe6`/`RechtRe7`'s exact `Matrix.Norms.L2Operator` interface!), and run it outputting to `workspace/s28_m8_lean_staging/` (NOT `AutoMath/` yet!).
   - Verify with an independent Python checker `src/s28_m8_verify_export.py` (stdlib only) that 100% of the exported `Int` SDD blocks, all 26,443 word-pattern polynomial identities, and all 9 scaled `Int` witnesses pass with ZERO error!

## Deliverables
1. `src/s28_m8_int_sdd_export.py`, `src/s28_m8_verify_export.py` (executed, exit 0), `src/s28_m8_gen_lean.py`
2. Exported pure-`Int` data in `workspace/s28_m8_int_export.json` (or split L/U/W JSONs) + staged Lean drafts in `workspace/s28_m8_lean_staging/`
3. Concise report `workspace/step28_report.md` and `workspace/step28_verdict.json` (include exact module count, max integer bit-width, max block size, and exact command to copy staged files into `AutoMath/` and run `lake build` once `step26` finishes). Do NOT touch `AutoMath/` or run `git commit`/`git push`.
