# Step 23: Lean 4 Formalization of `AutoMath/RechtRe5Upper` (`W_{5,5} <= I`, `n_0^+(5) = 5`) + Attack on `k = 2` Open Window `38 <= n <= 49`

You are working in `D:\AutoMath\recht_re4` with Lean 4 (`v4.36.0` + Mathlib `v4.36.0`), `AUTOMATH_LEAN_MEMORY_MB=4096`, Python `D:\python\python.exe`, `clarabel` in `D:\AutoMath\recht_re4\workspace\pylibs`, and RTX 5060 GPU (`cuda:0`).

**STRICT ISOLATION & ZERO-TRUST RULES**:
1. **DO NOT** touch or modify ANY file inside `AutoMath/RechtRe4/`, `AutoMath/RechtRe5/`, `AutoMath/RechtRe6/`, `AutoMath/RechtRe7/`, `AutoMath/RechtReL7Core/`, `AutoMath/WeakVar77/`, or `AutoMath/WeakVarK2/`! (Only add `AutoMath.RechtRe5Upper` to `AutoMath.lean`.)
2. **DO NOT** write any files to `C:`.
3. **ZERO SHORTCUTS IN LEAN 4**: NO `sorry`, NO `admit`, NO `axiom`, NO `native_decide`, NO `unsafe`, NO `implemented_by`. Standard 3 axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`). Zero warnings, zero unused imports (`audit_lean.py --mode full --strict-lint` MUST pass!).

---

## Mission 1 (FAST, CLEAN LEAN 4 WIN): `AutoMath/RechtRe5Upper/` (`W_{5,5} <= I` for ALL `d >= 1`)

We already have a referee-verified exact rational certificate `workspace/m5_n5_upper_cert.json` (81 Gram entries, 51 orbit classes, 10-bit entries, verified in Step 16 & Step 17: zero residual on all 51 classes, all 8 blocks strictly PD after removing the forced uniform-point kernel `A_i = I/5`!).

1. **Create & Freeze `AutoMath/RechtRe5Upper/Statement.lean`**:
   - Match `AutoMath/RechtRe6/Statement.lean` conventions (`open scoped ComplexOrder Matrix.Norms.L2Operator`, complex Hermitian PSD `A : Fin 5 → Matrix (Fin d) (Fin d) ℂ`, `avgDistinct5`, `avgAll`, `RechtRe5UpperHolds 5 d`, `norm_eq_opNorm`, `card_injective`, `hypotheses_nonvacuous`).
   - State cleanly:
     `def TargetProp : Prop := ∀ d : ℕ, 1 ≤ d → RechtRe5UpperHolds 5 d`
   - Run `audit_lean.py --mode statement`, verify 0 warnings, and freeze its SHA256 into `workspace/m5_upper_statement_sha256.txt`!
2. **Prove `AutoMath/RechtRe5Upper/Solution.lean`**:
   - You can reuse `AutoMath.RechtReL7Core.SDD` (or write a concise direct exact $LDL^T$ / dyadic SDD proof for the 8 tiny blocks — max block size is ONLY `8×8`, so the entire proof compiles in seconds under 4 GB RAM!).
   - Register `AutoMath.RechtRe5Upper` in `AutoMath.lean` (without touching any frozen module!).
   - Run `lake build AutoMath.RechtRe5Upper.Solution` and `D:\python\python.exe scripts\audit_lean.py --mode full --strict-lint --lean-root D:\AutoMath\recht_re4 --mod-name RechtRe5Upper --stmt-hash <SHA256> --out-json workspace\m5_upper_audit_full.json` with `AUTOMATH_LEAN_MEMORY_MB=4096`!
   - Confirm: 0 `sorry`, 0 warnings, 0 unused imports (including checking `public import` lines by hand!), only `{Classical.choice, Quot.sound, propext}`!

---

## Mission 2 (HIGH-VALUE OPEN FRONTIER): Narrow / Close the `k = 2` Window `38 <= n <= 49`

Currently for Recht–Ré's second inequality at `k = 2`:
- `2 <= n <= 37` holds (exact certificates for `3..28`, and Level 3 + sharp Lemma K `kappa_n = (sqrt(n)+1)/2` for `29..37`).
- `n >= 50` fails (exact rational witnesses at `50, 51`, Lean 4 for all `n >= 52`).
- **`38 <= n <= 49` is OPEN!**

Attack BOTH sides of `[38, 49]` systematically:
1. **Positive side (`n = 38` upward)**:
   - First check why Level 3 + sharp Lemma K had only `5e-7` excess at `n = 38`! Does **Level 4 + sharp Lemma K** (or adding a valid degree-4 cut from Lemma K / Cauchy–Schwarz, such as `P^2 <= (sqrt(n)+1)/2 * I` or `Q >= P^2 / n`?) achieve exact tightness at `n = 38, 39, 40, ..., 45`?!
   - For every `n >= 38` where an SDP relaxation is tight (`<= 1 - 1/n` to `< 1e-7`), extract and verify in **EXACT `Fraction` arithmetic** an exact rational certificate (`workspace/s23_k2_cert_n{n}.json`) with zero residual and positive exact $LDL^T$ pivots!
2. **Negative side (`n = 49` downward)**:
   - Test generalized multi-class / non-$S_m$-symmetric / complex Hermitian / higher-rank (`rank 2, 3, 4`) families on RTX 5060 GPU (`cuda:0`, `torch.float64`!) starting from the `n = 50` (`d = 50`) counterexample and also two-cluster class-1 (`S_{m_1} x S_{m_2}` with two distinct angles/weights!) to check whether `n = 49, 48, ...` can actually be refuted!
   - If ANY violation `> 1 - 1/n` is found for `n <= 49`, immediately round it to an **EXACT rational PSD witness** verified by `Fraction` `LDL^T`!

---

## Required Outputs
1. Kernel-verified `AutoMath/RechtRe5Upper/Statement.lean` & `Solution.lean` + `workspace/m5_upper_statement_sha256.txt` + `workspace/m5_upper_audit_full.json`.
2. Any new exact `k = 2` positive certificates (`n >= 38`) or rational counterexamples (`n <= 49`), plus `workspace/step23_verdict.json` and `workspace/step23_report.md`.
