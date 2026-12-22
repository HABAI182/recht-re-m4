# Step 10: Lean 4 Zero-Trust Formalization of `AutoMath/WeakVar77` (Pure-$\mathbb{Q}$ `(7, 7)` Counterexample) + World-First `m = 7` L7 SDP Probe

You are working in `D:\AutoMath\recht_re4` with Lean 4 (`v4.36.0` + Mathlib `v4.36.0`), Python `D:\python\python.exe`, `clarabel` in `D:\AutoMath\recht_re4\workspace\pylibs`, and RTX 5060 GPU (`cuda:0`).

**STRICT ISOLATION & SAFETY RULES**:
1. **DO NOT** touch or modify ANY file inside `AutoMath/RechtRe4/` or `AutoMath/RechtRe5/` (both are frozen, audited, and pushed).
2. **DO NOT** write any files to `C:`.
3. **ZERO SHORTCUTS IN LEAN 4**: NO `sorry`, NO `admit`, NO `axiom`, NO `native_decide`, NO `unsafe`, NO `implemented_by`. Standard 3 axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`). Zero warnings, zero unused imports. Always run `audit_lean.py --mode full --strict-lint` with `AUTOMATH_LEAN_MEMORY_MB=4096`!

---

## Mission 1 (PRIORITY #1 — FAST WORLD-FIRST LEAN 4 DELIVERABLE): `AutoMath/WeakVar77/`

Both independent hostile referees (R1: 72/72 PASS, R2: 83/83 PASS) gave **`GO`** to freeze and formalize our pure-$\mathbb{Q}$ counterexample at `(k, n) = (7, 7)` to Recht–Ré's **Second Inequality (`weak-variance-conj`, `arXiv:1202.4184`)** (strictly improving De Sa's NeurIPS 2020 `(10, 10)`!).

1. **Inspect existing conventions**: Read `AutoMath/RechtRe5/Statement.lean`, `AutoMath/RechtRe5/Counterexample.lean`, `lakefile.toml` (or `lakefile.lean`), and `workspace/wv_witness_7_7_rational.json` + `workspace/m6_referee_r2_report.md` (§3 & §5).
2. **Create `AutoMath/WeakVar77/Statement.lean`** (clean, self-contained, zero-ambiguity, true Mathlib Euclidean operator norm `Matrix.Norms.L2Operator`):
   - Define for `n k d : ℕ` and `A : Fin n → Matrix (Fin d) (Fin d) ℝ` (with `open scoped Matrix.Norms.L2Operator`):
     - `wordProd (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : Fin k → Fin n) : Matrix (Fin d) (Fin d) ℝ` computing the symmetrized product $A_{t(k-1)} \cdots A_{t(1)} A_{t(0)}^2 A_{t(1)} \cdots A_{t(k-1)}$ (double-check order against `wv_witness_7_7_rational.json` and `m6_referee_r2_verify.py` — note `A_{i_1} ... A_{i_{k-1}} A_{i_k}^2 A_{i_{k-1}} ... A_{i_1}` is identical by reversing index order!).
     - `E_wo n k d A := ((Nat.descFactorial n k : ℝ)⁻¹) • ∑ t ∈ (Finset.univ.filter Function.Injective), wordProd A t`
     - `E_wr n k d A := ((n ^ k : ℝ)⁻¹) • ∑ t : Fin k → Fin n, wordProd A t`
     - `WeakVarHolds (n k d : ℕ) : Prop := ∀ (A : Fin n → Matrix (Fin d) (Fin d) ℝ), (∀ i, (A i).PosSemidef) → ‖E_wo n k d A‖ ≤ ‖E_wr n k d A‖`
   - State the main theorem:
     `theorem weakVar77_counterexample (d : ℕ) (hd : 7 ≤ d) : ¬ WeakVarHolds 7 7 d`
     (And if super clean, ALSO check whether we can include `theorem weakVar89_counterexample` — ONLY if it compiles fast; do NOT let `(8, 9)` delay `(7, 7)`!).
   - Freeze `Statement.lean` (record its SHA256 in `workspace/weakvar77_statement_sha256.txt` and NEVER modify it once frozen!).
3. **Prove `AutoMath/WeakVar77/Solution.lean`** (importing `AutoMath.WeakVar77.Statement`):
   - Construct the exact $7 \times 7$ rational matrices `B_j = I + (g - 1)((1/7) J + (7/6) f_j f_j^T) + q (1 f_j^T + f_j 1^T)` with `g = 7/10, q = 2/7` (common denominator `980`), zero-padded to arbitrary `d ≥ 7` via `Fin.castLE` / embedding!
   - Prove `(B j).PosSemidef` cleanly (exact `S_7`-equivariant spectral decomposition or explicit `L D L^T` / `v^T B_j v >= 0` over $\mathbb{R}$!).
   - Prove `E_wr = α I + β J` with `β < 0` and exact `α = 8373425705724868418913806423 / 8681255332467200000000000000` (using exact 7-step recursion on the 2D `span{I, J}` algebra — ZERO `7^7 = 823543` tuple enumeration in Lean!!), hence `0 ⪯ E_wr ⪯ α I` on ALL of $\mathbb{R}^d$, so `‖E_wr‖ ≤ α` in Mathlib `Matrix.Norms.L2Operator`!
   - Prove `(1/7) * 1^T (E_wo 1) = 8443509232563857478522988903 / 8681255332467200000000000000 > α` (using the exact `S_7`-symmetry / 7-step state recursion on `(a, c_sum)` — ZERO `5040`-tuple enumeration in Lean!!), hence `‖E_wo‖ ≥ 1^T E_wo 1 / ‖1‖² > α ≥ ‖E_wr‖`!
4. **Build & Audit**:
   - Register `AutoMath.WeakVar77` cleanly in `lakefile` (if needed) without touching `RechtRe4` or `RechtRe5`.
   - Run `lake build AutoMath.WeakVar77.Solution` with `AUTOMATH_LEAN_MEMORY_MB=4096`.
   - Run `D:\python\python.exe scripts\audit_lean.py --mode full --strict-lint` targeting `AutoMath/WeakVar77/Statement.lean` and `AutoMath/WeakVar77/Solution.lean` (check `scripts\audit_lean.py --help` for exact flags!) and save the JSON audit output to `workspace/weakvar77_audit_full.json`!
   - Confirm: 0 `sorry`, 0 warnings, 0 unused imports, axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`!

---

## Mission 2 (FAST WORLD-FIRST PROBE — ~5 MIN): Recht–Ré First Inequality `m = 7` L7 SDP & Uniform Certificate Test!

Read `D:\AutoMath\recht_re4\workspace\duet_m7_ncsos_report.md`!
Key discovery: **L7 for `m = 7` uses the EXACT SAME 1,008 Gram entries, 636 orbit equalities, and `28×28` largest block as our already-built `workspace/blocks_m6_L7.pkl`** — literally just changing the objective column to `y_{abcdefg}` (the all-distinct length-7 orbit)!
1. Write `src/m7_orbit_sdp.py` reusing `workspace/blocks_m6_L7.pkl` (0.3s per `n`!) and run **BOTH lower (`sup(-W_7)`) and upper (`sup(+W_7)`)** at:
   `n = 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 25, 31, 32, 100`.
   Verify sanity checks first (De Sa `(7,7)` `-337/216`, `(7,8)` `-64/49`, `(7,9)` `-559/512`, scalar point `y_w = n^-|w|` giving `+1`!).
2. **CHECK IMMEDIATELY**:
   - At what smallest `n` does L7 certify **lower side `< 1.0`**? (Does L7 ALREADY certify **`n = 10`** or **`n = 11`**?!)
   - At what smallest `n` does L7 certify **upper side `<= 1.0`**? (Does L7 ALREADY certify **`n = 8`** or even **`n = 7`**?!)
   - Also run a quick 15-second exact/GPU check on Channel 12's `(7, 7)` upper-side seeds (`U1` Fano ETF, `U2` spin-1 7-point 2-design, `U4` octahedral padding) and `(7, 10)` lower-side seed (`L1` De Sa neighborhood)!
3. **IF L7 certifies `lower < 1` from `n_L` (e.g. `10` or `11`) and `upper <= 1` from `n_U` (e.g. `7` or `8`)**:
   - IMMEDIATELY run our `m6_uniform.py` / `m6_uniform_exact.py` pipeline adapted for `m = 7` (`src/m7_uniform.py`) to test whether **SINGLE UNIFORM RATIONAL-IN-`n` CERTIFICATES** (`workspace/m7_uniform_cert_L.json` for `n >= n_L` and `workspace/m7_uniform_cert_U.json` for `n >= n_U`) verify cleanly in exact rational arithmetic (NO Zhong `n >= 32` needed!!)!

---

## Required Outputs
1. Kernel-verified `AutoMath/WeakVar77/Statement.lean` & `AutoMath/WeakVar77/Solution.lean` + `workspace/weakvar77_statement_sha256.txt` + `workspace/weakvar77_audit_full.json`.
2. `src/m7_orbit_sdp.py` (+ `m7_uniform` certs if feasible!) and `workspace/step10_verdict.json` summarizing BOTH Mission 1 (Lean 4 audit status) and Mission 2 (`m = 7` L7 table, `n_0^-(7)`, `n_0^+(7)`, and uniform cert status!).
