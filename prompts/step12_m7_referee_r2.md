# Hostile Referee Round 2: Completely Independent Second-Pass Audit of Recht–Ré `m = 7` Exact Threshold (`n_0^-(7) = 11`, `n_0^+(7) = 9`, `n_0(7) = 11`)

You are acting as the **SECOND INDEPENDENT HOSTILE REFEREE** in `D:\AutoMath\recht_re4`.
Round 1 (`workspace/m7_referee_r1_report.md`) passed ALL 73/73 mathematical checks (`PASS` on maths, `CONDITIONAL` solely on crediting Zhong `arXiv:2610.04874` §1.1 for the `2/π²` family, which we accept and adopt!).
Your mission is to perform a **completely independent, zero-shared-code second-pass mathematical audit** of the **$m = 7$ exact threshold theorem** (`n_0^-(7) = 11`, `n_0^+(7) = 9`, two-sided `n_0(7) = 11`) AND verify the exact **Lean 4 data readiness** (including dyadic SDD positivity of every $s = n - n_0$ coefficient matrix AND the frame-matrix $N_\lambda$ linear solve from Channel 14!).

**STRICT ZERO-SHARED-CODE & ISOLATION RULES**:
1. Write your OWN completely independent scratch verifier `D:\AutoMath\recht_re4\src\m7_referee_r2_verify.py` (using ONLY Python stdlib `fractions`, `json`, `math`, `itertools`, plus `numpy`/`sympy`).
   - **FORBIDDEN**: DO NOT import or copy code from `src/m6_*.py`, `src/m7_*.py`, `src/ncsos_lib.py`, `src/cert_lib.py`, `src/wv_*.py`, `src/rr_lib.py`, OR `src/m7_referee_r1_verify.py`!
2. **DO NOT** modify `AutoMath/RechtRe4/`, `AutoMath/RechtRe5/`, `AutoMath/WeakVar77/`, or any certificate JSON file in `workspace/`.
3. **DO NOT** write any files to `C:`. Use `D:\python\python.exe`.

---

## Mandatory Hostile Checks

### Check 1 — Independent Verification of `m7_uniform_cert_L.json` (`n >= 11`) & `m7_uniform_cert_U.json` (`n >= 9`)
1. Independently re-derive the 1,156-pattern symbolic identity for $I + W_{7,n}$ (`L`) and $I - W_{7,n}$ (`U`) as exact rational functions of $n$, verifying ZERO residual on EVERY word pattern of length $\le 7$.
2. Independently rebuild all 14 isotypic block matrices $M_\lambda(n)$ for both `L` and `U` using **Young character projectors** (checked against irreducible characters on $S_8, S_9, S_{10}$, different from R1's polytabloids!).
3. Express each block (after cancelling $(1 - j/n)$ factors and applying the positive $n$-power multipliers needed) directly in **$s = n - 11$** (`L`, all 14 blocks) and **$s = n - 9$** (`U`, 13 blocks + `U:Ak_0` at exact points `n = 9..31` plus shifted tail `s' = n - 32`!), and verify **BOTH** exact `Fraction` $LDL^T$ **AND** exact lower-triangular dyadic $T$ (`T^T C T` strictly diagonally dominant!) for EVERY single constant coefficient matrix!
4. Confirm exact forced kernel `y_w = n^{-|w|}` for `U:Ak_0` identically in $n$, concrete random complex PSD matrix spot-checks at `n = 9, 10, 11, 12` (`d = 2, 3`, error `< 1e-12`), and negative controls (`L` NOT PSD at `n = 10`, `U` NOT PSD at `n = 8`, tampered entry rejected!).

### Check 2 — Exact Counterexamples for `m = 7` (Lower `n = 7, 8, 9, 10`; Upper `n = 7, 8`)
Independently verify in **EXACT `Fraction` arithmetic** (PSD via `LDL^T`, exact sum / `λ_max((sum A_j)/n)`, and exact brute-force / DP evaluation of $W_{7,n}$!):
1. Lower `n = 7, 8, 9`: De Sa (`-337/216`, `-64/49`, `-559/512`) AND verify pure-$\mathbb{Q}$ integer-scaled variants (e.g., $\kappa$ rational!) for each of `n = 7, 8, 9` so Lean 4 needs zero square roots!
2. Lower `n = 10`: BOTH `workspace/m7_witness_n10_rational.json` (`ratio = 1383778589539536/1347646586640625`) AND R1's cleaner unital rational witness `β = 11/200, κ = 2/5` (`sum A_j = 10 I`, value `-65667056049/62500000000 = -1.050673`)!
3. Upper `n = 7`: BOTH `workspace/m7_witness_upper_n7.json` AND the ultra-clean $3 \times 3$ spin-1 octahedron + $A_7 = I$ (`W = (81/80) I_3`) AND the $3 \times 3$ Fano ETF (`W = (437/360) I_3`, check exact matrix entries!).
4. Upper `n = 8`: `workspace/m7_witness_upper_n8.json` — verify exact PSD, exact `λ_max((sum A_j)/8)` on the FULL space $\mathbb{R}^d$, and exact strict violation `> 1`!

### Check 3 — Crucial Pre-Flight Check for Shared Lean 4 Frame Bridge (Channel 14 Risk #1!)
Read `workspace/duet_m6_lean4_dyadic_sdd_report.md` (§2.3–2.6)!
Channel 14 flagged ONE key pre-flight check before writing `AutoMath/RechtReL7Core`:
- Verify on `m6_uniform_cert_L.json` (or `m7_uniform_cert_L.json`) that solving the exact linear system `(★)` over $\mathbb{Q}(n)$ for the 14 frame matrices $N^\lambda(n)$ produces matrices with the **EXACT SAME inertia (strictly positive definite!)** as $M_\lambda(n)$! Report whether Channel 14's Option A (run $s$-expansion + dyadic SDD directly on $N^\lambda$) works cleanly!

---

## Required Outputs
1. `D:\AutoMath\recht_re4\src\m7_referee_r2_verify.py` — Standalone zero-import independent verifier (exits `0` only if ALL checks pass).
2. `D:\AutoMath\recht_re4\workspace\m7_referee_r2_verdict.json` — Strict JSON with `"verdict": "PASS" | "CONDITIONAL" | "FAIL"`, full audit results for Checks 1–3, and explicit `GO` / `NO-GO` for freezing `AutoMath/RechtRe7/Statement.lean`!
3. `D:\AutoMath\recht_re4\workspace\m7_referee_r2_report.md` — Concise second-pass hostile referee report + Frame-Bridge pre-flight verdict.
