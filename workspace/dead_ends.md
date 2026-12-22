# Dead Ends Log — `recht_re4` (Recht–Ré Noncommutative AM–GM Conjecture, $m = 4$)

> Every failed search regime, false structural hypothesis, or blocked proof/SOS path MUST be logged here (2–4 lines each) so fresh sessions never repeat failed directions.

*(Initialized 2026-12-22)*
- 2026-12-21: WebSearch denied in this environment -> no online literature check possible. Zhao's paper itself (intro) says Lai-Lim verified (m,n)=(4,4),(4,5) computationally, so contract's "open even for n=4" is inaccurate.
- 2026-12-21: Counterexample for m=4 is numerically EXCLUDED for n in 4..1000: exact (convex Positivstellensatz) S_n-reduced SDP gives U4 optimum = c_n, L4 ratio 0.93644 (n=4) falling to 1/4. Do not burn GPU on counterexample hunts.
- Homogeneous Loewner c_n P^4 -+ S_4 >= 0 is FALSE for both signs (n=4,d=3 violations 0.25 / 0.37 relative). Only the slice form (sum A_i <= I) holds.
- NC-SOS with plain degree-2 squares + degree-1 multipliers of A_i is INFEASIBLE; multipliers g^* A_k g with deg g = 2 are needed.
- Polynomial-in-n ansatz must build in A1t_44 = n*A0t_11 + W/n, otherwise the joint SDP is ill-conditioned and fails.
- Rounding L4 on an integer-only grid gave minors negative for non-integer n in (4.07,4.98) (logs/cert_L_failed_v1.json); include non-integer grid points near n=4.
- RESOLVED: m=4 holds for all n>=4 via cert_U.json / cert_L.json (see step1_proof_blueprint.md). Do not reopen Path A.

## Referee R1: global SOS for the L:A0_triv determinant (false lemma)
- Tried to certify p(s) = 175s^4+400s^3-1534s^2+2288s+911 (s = n-4) as a sum of squares on all of R. Impossible: p(-3) < 0.
- Use the half-line form instead: p = 175s^4 + 400s(s-767/400)^2 + (326911/400)s + 911, positive for s >= 0.

## Step 3A: Lean statement pitfalls
- `PartialOrder ℂ` (needed by `PosSemidef`) is scoped: use `open scoped ComplexOrder`. The norm needs `open scoped Matrix.Norms.L2Operator`.
- Without `module` at the top of the file, lake warns on every Mathlib import. `set_option linter.style.header false` works only directly after the imports, before the module docstring.
- `norm_num [vecMulVec_apply]` on `vecMulVec ![..] ..` rewrites to nested `vecCons` and gets stuck. State the entry formula by `rfl` and use `simp only` with it.
- The import check in `audit_lean.py --mode full` only sees lines starting with `import`, not `public import`; test those by hand.

## Step 3B: Lean solution notes
- `audit_lean.py --mode full` hits its default 1536 MB Lean cap while importing the finished modules. Run it with `AUTOMATH_LEAN_MEMORY_MB=4096`.
- Do not start more than about 3-4 Lean processes at once here. About 14 in parallel exhausted memory and gave false "failed to read file" errors.
- Do not sum the two-row term over embeddings of `Fin 4`. The projection `X x y - (s x + s y)/(N-2) + t/((N-1)(N-2))` summed over ordered pairs gives the same form, with weights that have no pole at n = 4.
- Fix the middle letter `A k`: all length-5 words then cancel for each k separately, so no sum over k is needed there. Only lengths 2-4 need the sum over k.
- `simp` never applies a lemma whose sides differ only by swapping two sums; use `rw` with the pulled-out form (`alt_comm`).

## Step 5: m = 5
- The m = 4 substitution A1t_44 = n*A0t_11 + W/n makes the joint ansatz infeasible (t = -10 to -150). Use A1t_44 = n*A0t_11 - eps*n(n-3)(n-4)/((n-1)(n-2)) + W/n.
- GPU search for R_- at n = 6, 7 stalls below the SDP value for d <= 5 (0.9033 at n = 6). Use d >= 6, r = 4.
- RESOLVED: m = 5 holds for all n >= 6 (`m5_certificate_exact.json`). Do not search for counterexamples at n >= 6.
- WebSearch is still denied, so the literature check for m = 5 is open.

## Step 5B: referee round 1 notes
- In sympy `field("s", QQ)`, compare values by `a - b == 0`; `==` can miss equal constants such as 5/32 (false alarm only, never a false pass).
- The m = 4 Lean pair weight is r = 4*q/(N*(N-3)), not q/(N)_4. At n = 5 neither the U nor the L Gram matrices are PSD; do not try to extend this certificate to U5 at n = 5.

## Step 5C: referee round 2 notes
- `decide +kernel` gets stuck on sums over `Fin 5 ↪ Fin 5` (that `Fintype` instance does not reduce in the kernel). Reindex to `Equiv.Perm (Fin 5)` with `Fintype.sum_bijective` and work over `GaussianInt`; this then takes seconds.
- The vectors (1,0) and (0,1) do NOT witness the n = 5 violation; use w = (1,1). Working Lean proof: `workspace/scratch/m5_r2_threshold_module.lean`.

## Step 6A: m = 5 statement freeze
- The negative clause `∀ d ≥ 2, ¬ RechtRe5Holds 5 d` is already proved against the frozen statement in `workspace/scratch/m5_statement_check.lean` (`negative_clause`): conjugate the d = 2 witness by the coordinate isometry V, which preserves products and norms. Reuse it in `Solution.lean`.
- For `Vᴴ * V = 1`, a single `simp [.., Matrix.one_apply, eq_comm]` gets stuck on a sum of nested `if`s. Rewrite the entries of V to `if x = castLE k then 1 else 0` first, then use `Finset.sum_ite_eq'`.

## Step 6B: m = 5 Lean solution notes
- `field_simp` renormalizes the inside of a denominator with a negative coefficient (`3*s^3 + 19*s^2 - 8*s + 84`), so a hypothesis `_ ≠ 0` in the original form is not matched and `ring` is left with an inverse. Replace the factor by a variable `q` first, then `field_simp`, `subst`, `ring` (done in `src/m5_gen_pos.py`).
- The L5 block `t` in the elimination order of the generator has this one signed factor (positive for s >= 0 by `nlinarith`); all other weights have nonnegative coefficients.
- RESOLVED: `RechtRe5.target_proof` passes the full audit. `src/m5_check_modules.py` checks tokens, warnings and unused `public import` lines of all modules, which `audit_lean.py` does not do.

## Step 7: m = 6 and weak variance k = 2
- L6 for m = 6 is unbounded for both signs and every n (degree-6 part has zero Gram diagonal). Start at L7.
- RESOLVED (exact, not refereed): m = 6 holds iff n >= 8, uniform certificates `m6_uniform_cert_{L,U}.json`. Do not search for counterexamples at n >= 8.
- Uniform ansatz: use the invariant kernels K(u,v) as unknowns, not Gram matrices. All entries are O(1) in n; growth exponents n^(shared letters) make the fit fail.
- k = 2: level 3 is tight only for n <= 28; level 4 is already loose at n = 60. Adding I - A_a >= 0 or I - A_a^2 >= 0 changes nothing. Do not try a uniform level-3 certificate.
- Moment scaling matters: a bad one gave clean-looking wrong values (L7 0.096 instead of 0.448 at n = 100; k = 2 L4 below the attained 1 - 1/n). Always compare two scalings and a known feasible point.
- WebSearch is still denied; literature status of the m = 6 lower side is open.

## Step 8: m = 6 referee round 1
- RESOLVED: `m6_uniform_cert_{L,U}.json` pass an independent audit (`src/m6_referee_r1_verify.py`, 72 checks).
- Do not test full kernels with an absolute 1e-12 threshold: norms reach 1.8e5, so the exact zero eigenvalue of U:K_1 shows up as about 1e-12. Deflate y_w = n^-|w| or use exact block pivots.
- The rational second-inequality witnesses are not unital (sum B_j and sum B_j^2 are not multiples of I). Only the ratio |E_wo|/|E_wr| exceeds 1; at (7,7) E_wo alone is 0.973.
- Lean, U:Ak_0: use exact points n = 7..28 plus one tail interval n >= 29 instead of 8 subintervals.

## Step 9: m = 6 referee round 2
- RESOLVED: `m6_uniform_cert_{L,U}.json`, the rational witnesses and all 26 `wv_k2_cert_n*.json` pass (`src/m6_referee_r2_verify.py`, 83 checks, 22 s).
- The k = 2 files omit a block weight 1/|C_T| and the 1/n in front of the A_k sum; without them the identity does not close.
- Expansion in s after cancelling all factors 1 - j/n is not positive definite term by term for L:Ak_0, L:Ak_11, U:Ak_0 (n >= 29) and U:Ak_11. Multiply by n, n^5, n^4, n first.
- At (7,7) the norm of E_wr is attained orthogonally to the all-ones vector. Never bound it by testing the all-ones vector alone.

## Step 10: WeakVar77 in Lean, and m = 7
- RESOLVED: `AutoMath/WeakVar77` (k = n = 7, d >= 7) passes the full audit. Statement frozen, hash in `weakvar77_statement_sha256.txt`.
- Lean: `∀ a b, M j b a = M j a b` for a matrix-valued def finds no `Decidable` instance. State it as an equality of matrices and use `decide +kernel`.
- RESOLVED (exact, not refereed): m = 7 fails for n = 7, 8, 9, 10 and holds for n >= 11 (`m7_uniform_cert_{L,U}.json`, `m7_witness_n10_rational.json`). L9 is not needed.
- GPU Adam with a normalised lambda_max stalls (0.936 at (7,10)). Building sum A_i = I in by Cholesky and running L-BFGS on CPU gives 1.0512 in seconds (`src/m7_smooth_probe.py`).
- U at n0 = 9: degree 1 with 12 bits and 6 subintervals fails on Ak_0; degree 2 with 14 bits passes.
- The n = 8 upper violation (1.0405) is not in the one-orbit S_n family; that family gives only 1.

## Step 11: m = 7 referee round 1
- RESOLVED: `m7_uniform_cert_{L,U}.json` and all m = 7 witnesses pass an independent audit (`src/m7_referee_r1_verify.py`, 73 checks, 30 s in parallel).
- NOT NEW: the one-parameter S_n family and the constant 2/pi^2 are in arXiv:2610.04874, section 1.1 (alpha = 1-beta). Only the choice m*phi = j*pi instead of (m-1)*theta = l*pi is an improvement. Read the local source in `papers/` before claiming novelty.
- s_n = arccos(1-1/n). The estimate sin x < x alone does not cover the diagonal at m = 5 and m = 20; use the exact criterion n < 1/(1-cos(j pi/m)).
- sympy `charpoly(t)` returns a polynomial in a different symbol if t has assumptions; use det(t*I - M).

## Step 12: m = 7 referee round 2
- RESOLVED: `m7_uniform_cert_{L,U}.json` and all m = 7 witnesses pass a second audit (`src/m7_referee_r2_verify.py`, 320 checks, 7 s). Frame matrices N have the same inertia as M; Option A works.
- Do not expand Gram blocks built from raw word sums in s: the degree in n differs per feature and the top coefficients are singular. Use averages over the free letters, or the frame matrix N.
- U:Ak_0 on N does not need n = 9..31 point by point: n = 9 alone, then s = n - 10. For the two-sided theorem expand every U block from n = 11.
- The 81/80 octahedron is (3/2)(J^2 +- J), not I +- J (that gives -17/45). `checkSDD` costs about 7 s of kernel time per 28 x 28 matrix, so use one module per large block.

## Step 14: RechtRe6 in Lean
- RESOLVED: `RechtRe6.target_proof` (lower bound iff n >= 8, upper bound iff n >= 7 for n >= 6, d >= 7). Statement frozen, hash in `m6_statement_sha256.txt`.
- `ZPoly.shift` leaves one trailing zero, so `degLE` fails in split mode if D is the true degree + 1. The generator now copies the Lean list lengths and adds a zero coefficient matrix with T = 1. m = 7 at native n0 needs the same fix (it is in `l7_gen_lean.py`).
- Generator call: `--emit AutoMath --root AutoMath`. The script appends `RechtRe<m>` itself; passing `AutoMath\RechtRe6` nests the folder.
- For the De Sa family no sum over used index sets is needed: the sum of all entries of a word is the same for every injective t (extend t to a permutation with `Equiv.Perm.isMultiplyPretransitive`).
- `decide +kernel` over 720 permutations: use the rank-one form `v * (chain of inner products) * vᴴ`, not six matrix products, whose entries are expanded again for every path.
- `leanchecker` here: every named target costs a full scan of the Mathlib folder (about 25 s), and a prefix target with several threads crashed (segfault, also on the core). Use `workspace/scratch/s14/Replay.lean` (same kernel replay, no scan) with one module per process; ten per process exhausts memory ("failed to read file").
