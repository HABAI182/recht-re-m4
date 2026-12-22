# Step 18: Lean 4 Zero-Trust Formalization of `AutoMath/WeakVarK2` (All `n ≥ 52`) + Exact `m = 8` Pruned-L9 (`P0`) Uniform Certificates (`n_0^-(8) = 14`, `n_0^+(8) = 11`)

You are working in `D:\AutoMath\recht_re4` with Lean 4 (`v4.36.0` + Mathlib `v4.36.0`), `AUTOMATH_LEAN_MEMORY_MB=4096`, Python `D:\python\python.exe`, and `clarabel` in `D:\AutoMath\recht_re4\workspace\pylibs`.

**STRICT ISOLATION & ZERO-TRUST RULES**:
1. **DO NOT** touch or modify ANY file inside `AutoMath/RechtRe4/`, `AutoMath/RechtRe5/`, `AutoMath/WeakVar77/`, `AutoMath/RechtRe6/`, `AutoMath/RechtRe7/`, or `AutoMath/RechtReL7Core/`! (Only add `AutoMath.WeakVarK2` imports to `AutoMath.lean`.)
2. **DO NOT** write any files to `C:`.
3. **ZERO SHORTCUTS IN LEAN 4**: NO `sorry`, NO `admit`, NO `axiom`, NO `native_decide`, NO `unsafe`, NO `implemented_by`. Standard 3 axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`). Zero warnings, zero unused imports (`audit_lean.py --mode full --strict-lint` MUST pass!).

---

## Mission 1 (PRIORITY #1 — CLEAN UNIFORM LEAN 4 THEOREM): `AutoMath/WeakVarK2/`

Read `workspace/s16_referee_report.md` (§3 and §7) and `AutoMath/WeakVar77/Statement.lean`!
Step 17's independent hostile referee (`122/122 PASS`) verified a one-parameter uniform family in $m = n - 2$ proving that Recht–Ré's second inequality (`weak-variance-conj`) at $k = 2$ FAILS for **every integer $n \ge 52$ and every dimension $d \ge n - 1$**!

1. **Create & Freeze `AutoMath/WeakVarK2/Statement.lean`**:
   - Match `AutoMath/WeakVar77/Statement.lean` conventions (`Matrix.Norms.L2Operator` over `Matrix (Fin d) (Fin d) ℝ`, `wordProd`, `E_wo`, `E_wr`, `WeakVarHolds`, `norm_eq_opNorm`, `card_injective`, `wordProd_two`, `hypotheses_nonvacuous`).
   - State cleanly:
     `def TargetProp : Prop := ∀ n d : ℕ, 52 ≤ n → n - 1 ≤ d → ¬ WeakVarHolds n 2 d`
   - Run `audit_lean.py --mode statement`, verify 0 warnings, and freeze its SHA256 into `workspace/weakvark2_statement_sha256.txt` BEFORE writing the proof!
2. **Prove `AutoMath/WeakVarK2/Solution.lean`** (following `s16_referee_report.md` §7):
   - Work in $\mathbb{R} \oplus \mathbb{R}^m$ (`m = n - 2 ≥ 50`, dimension $m + 1 = n - 1$, zero-padded cleanly to arbitrary $d \ge n - 1$!).
   - Define the exact matrices over $\mathbb{R}$:
     - $A_b = \phi\phi^T + \tau v_b v_b^T$ ($b \in \mathrm{Fin}\, m$) with $v_b = e_b + \frac{2}{m}\mathbf{1}$, $\tau = \sqrt{\frac{1001 m (m+2)}{4500 (m+8)}}$ (explicit `Real.sqrt`, trivially $\tau > 0$ so $A_b \succeq 0$ directly as sum of two rank-1 PSD matrices!).
     - $A_\pm = w_\pm w_\pm^T$ with $w_\pm = \sqrt{1 - q}\,\phi \pm \sqrt{\frac{q}{m}}\,\mathbf{1}$, $q = \frac{1}{2000}$ (trivially rank-1 PSD!).
   - Compute $P, Q, T, W = T - Q$ algebraically in the 3-component subspace `t φ φ^T + α I_m + β J_m` (ZERO dense matrix enumeration, ZERO `decide`!).
   - Prove `T ⪯ T_φ I` via `(\sum x_i)^2 ≤ m \sum x_i^2` and the three univariate polynomial inequalities in `t = m - 50 ≥ 0` (all coefficients of one sign -> `nlinarith` / `positivity`!).
   - Conclude `‖E_wr‖ < ‖E_wo‖` in Mathlib `Matrix.Norms.L2Operator`, proving `target_proof : TargetProp`!
3. **Build & Audit**:
   - Register `AutoMath.WeakVarK2` in `AutoMath.lean` (WITHOUT touching any frozen module!).
   - Run `lake build AutoMath.WeakVarK2.Solution` and `D:\python\python.exe scripts\audit_lean.py --mode full --strict-lint --lean-root D:\AutoMath\recht_re4 --mod-name WeakVarK2 --stmt-hash <SHA256> --out-json workspace\weakvark2_audit_full.json` with `AUTOMATH_LEAN_MEMORY_MB=4096`!
   - Also check `public import` hygiene by hand and verify `git status --short AutoMath\RechtRe4 AutoMath\RechtRe5 AutoMath\WeakVar77 AutoMath\RechtRe6 AutoMath\RechtRe7 AutoMath\RechtReL7Core` is empty!

---

## Mission 2 — Exact Uniform Rational Certificates for `m = 8` via Pruned L9 (`P0`: `n_0^-(8) = 14`, `n_0^+(8) = 11`)

Step 17 discovered that Channel 17's pruned L9 basis **`P0`** (injective words of length $\le 4$, largest block `30×30`, 1,795 Gram entries, 1,301 equalities; `src/m8_pruned_l9_probe.py`) ALREADY hits:
- `(8, 14)` lower: `0.98475` (matching Zhong's attained `0.984755`!)
- `(8, 15)` lower: `0.94187`
- `(8, 11)` upper: `1.00000`
- `(8, 12)` upper: `1.00000`

Now push `P0` all the way to **EXACT RATIONAL CERTIFICATES**:
1. First solve `P0` across `n = 8..20, 25, 31, 32, 100` (lower & upper) to map the full `m = 8` `P0` landscape (`workspace/m8_p0_table.json`).
2. Adapt our proven uniform rational certificate pipeline (`src/m6_uniform.py` / `src/m6_uniform_exact.py` / `src/m7_uniform.py`) to `P0` (`src/m8_p0_uniform.py` & `src/m8_p0_uniform_exact.py`):
   - Build exact uniform rational certificates for:
     - **Lower side (`W_8 >= -I`) for ALL `n >= 14`** -> `workspace/m8_p0_uniform_cert_L.json`
     - **Upper side (`W_8 <= I`) for ALL `n >= 11`** -> `workspace/m8_p0_uniform_cert_U.json`
   - (If uniform interpolation at `n = 11` or `n = 14` is delicate, ALSO test exact finite-$n$ rational certificates for `n = 14..31` lower and `n = 11..31` upper — Zhong Theorem 1.2 already covers `n >= 32` — though a uniform certificate for ALL $n \ge 14$ / $n \ge 11$ without Zhong is strongly preferred!)
3. Write a completely separate, zero-shared-code exact rational verifier `src/m8_p0_verify_uniform.py` verifying:
   - Exact zero residual on ALL `P0` word patterns as rational functions of $n$,
   - Exact positive `Fraction` $LDL^T$ pivots for every block across all $n \ge n_0$ (with forced kernel `y_w = n^{-|w|}` for `U`),
   - Random complex PSD matrix identity spot-checks (`< 1e-12`),
   - Negative controls (tampered entry rejected, `L` fails at `n = 13`, `U` fails at `n = 10`)!
4. Also confirm exact rational lower witnesses at `(8, 8)..(8, 13)` (we already have exact rational upper witnesses at `(8, 8)` via padding, `(8, 9)` and `(8, 10)` via `s16_m8_n9/10_upper_rational.json`!).

---

## Required Outputs
1. Kernel-verified `AutoMath/WeakVarK2/Statement.lean` & `Solution.lean` + `workspace/weakvark2_statement_sha256.txt` + `workspace/weakvark2_audit_full.json`.
2. `workspace/m8_p0_uniform_cert_L.json`, `workspace/m8_p0_uniform_cert_U.json` (or finite certs if needed), `src/m8_p0_verify_uniform.py`, and `workspace/step18_verdict.json` summarizing BOTH missions cleanly.
