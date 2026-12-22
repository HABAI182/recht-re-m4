# Step 25: Independent Hostile Referee of Step 24 (`n = 38` Cert & Uniform `39..9.8M` Family) + Ordered-Pairs Witnesses for `n = 50, 51`

## Context & Hard Constraints
- Workspace: `D:\AutoMath\recht_re4`.
- **DO NOT touch** any of the 8 frozen Lean modules (`RechtRe4`, `RechtRe5`, `RechtRe5Upper`, `RechtRe6`, `RechtRe7`, `RechtReL7Core`, `WeakVar77`, `WeakVarK2`).
- **Time budget**: Complete cleanly within **11 minutes** (before nightly power-cut backup at 23:20 Beijing). Keep scripts fast, minimal, and exact.
- **Role**: You are an **independent hostile referee** auditing the newly produced Step 24 artifacts in a fresh session, with zero reliance on any Step 24 verifier code.

## Mission 1: Zero-Import Hostile Referee of `workspace/s24_k2_cert_n38.json`
Write `src/s25_k2_cert38_referee.py` using **ONLY Python standard library** (plus optional `numpy` ONLY for an independent dense random-matrix sanity check; all proof checks must use exact `fractions.Fraction` / `int`). Do NOT import any `src/s24_*.py` file.

Your referee must verify ALL of the following from first principles:
1. **Exact Lemma K bound direction**: Check exact integer arithmetic `(2*c^2 - 1)^2 >= 38` (with `2*c^2 - 1 > 0`, where `c` is the certificate's rational bound in `P <= c*n*I`). Explicitly confirm `c >= sqrt((sqrt(38)+1)/2)` so `T <= n^2 I` implies `P <= c*n*I` via Lemma K (`lam_max(P)^2 <= ((sqrt(n)+1)/2) * lam_max(T)`), NOT the reverse direction.
2. **Complete algebraic identity from scratch**:
   - Independently enumerate all $S_{38}$-equivalence classes (word patterns) of length $\le 8$ on alphabet $\{1,\dots,38\}$ and confirm the count (5,296) and exact combinatorial orbit sizes / contraction factors.
   - Reconstruct the coefficient of EVERY word pattern in the RHS
     $$\sum K_0(u,v) u^* v + \sum_k K_A(u,v;k) u^* A_k v + \sum K_T(u,v) u^* (n^2 - T) v + \sum K_P(u,v) u^* (c n - P) v$$
     directly from the raw JSON entries of `workspace/s24_k2_cert_n38.json`, and verify exact equality with the LHS `n(n-1) - W` (where `W = sum_{a!=b} A_b A_a^2 A_b`, `T = sum_{a,b} A_b A_a^2 A_b`, `P = sum_a A_a^2`) on EVERY word pattern (zero residual everywhere).
3. **Exact PSD verification of all kernel operators**:
   - Independently check that every symmetry block of `K0`, `K_A`, `K_T`, `K_P` is symmetric and positive semidefinite (or positive definite) using exact rational `LDL^T` (exact `Fraction` pivots `>= 0` and exact zero-row check when pivot is `0`), AND independently verify that the block decomposition spans the full word space (sum of dimensions / multiplicities matches the exact number of words at each length).
4. **Independent concrete PSD matrix sanity check (anti-convention / anti-normalization trap)**:
   - Evaluate BOTH LHS `n(n-1) I - W` and the explicit RHS operator directly as dense `d x d` matrices (no word-pattern shortcut!) on at least 5 random tuples of $n = 38$ real symmetric PSD matrices (e.g., `d = 2, 3, 4`) normalized so `lam_max(T) <= 38^2`, and verify:
     - exact matrix identity `||LHS - RHS||_op < 1e-10` (confirming zero sign, transpose, adjoint, or combinatorial multiplicity bugs!), and
     - every one of the 4 RHS Gram terms is numerically PSD (`lam_min >= -1e-10`).
5. **Negative controls**:
   - Confirm the referee rejects `n = 39`, rejects flipping the sign of a single entry, and rejects perturbing one entry by `10^-15`.

## Mission 2: Independent Spot-Audit of `src/s24_k2_uniform_pairs.py` + Ordered-Pairs Witnesses for `n = 50, 51`
1. Audit the mathematical argument in `src/s24_k2_uniform_pairs.py` (especially: exact algebraic reduction from the 10-parameter ordered-pairs family to the 9 polynomials in `t = n^(1/4)`, exact Descartes sign-variation interval verification on `[2.498, 56]` covering `39 <= n <= 9,834,496`, and exact match between the symbolic polynomial values and direct exact integer matrix evaluation at `n = 39, 45, 50, 51`).
2. Extract/round exact pure-rational ordered-pairs witnesses **`workspace/s25_k2_witness_n50.json`** and **`workspace/s25_k2_witness_n51.json`** in the **exact same JSON schema** as `workspace/s23_k2_witness_n39..n49.json`, and verify BOTH with the independent zero-import referee `src/s24_k2_pair_referee.py` (or extend a clean check script `src/s25_k2_verify_50_51.py` that checks all 13 witnesses `n = 39..51` uniformly). This prepares all 13 integers `39..51` in one uniform schema for tomorrow's Lean 4 `AutoMath/WeakVarK2Sharp` build!

## Deliverables
1. `src/s25_k2_cert38_referee.py` (executed, exit 0)
2. `workspace/s25_k2_witness_n50.json`, `workspace/s25_k2_witness_n51.json`, and verification script `src/s25_k2_verify_50_51.py` (executed, exit 0)
3. `workspace/step25_referee_report.md` and `workspace/step25_verdict.json` (concise, factual, sober — report any flaw immediately if found; do NOT git commit/push, the orchestrator handles git).
