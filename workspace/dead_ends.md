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

## Step 15: RechtRe7 in Lean
- RESOLVED: `RechtRe7.target_proof` (lower bound iff n >= 11, upper bound iff n >= 9 for n >= 7, d >= 10). Statement frozen, hash in `m7_statement_sha256.txt`.
- The audited 9 x 9 upper witness at n = 8 has 9-digit entries and needs a separate bound on lambda_max. `m7_witness_upper_n8_unital.json` is easier: entries below 2400, sum exactly 2400 I, ratio 1.0133. Rounding below scale c = 300 needs so much added identity that the ratio drops below 1.
- No enumeration of 40320 tuples: recursion on subsets with a stored table (`CounterexampleRecursion.lean`), 255 vectors. Checking the whole table in one `decide +kernel` builds, but its kernel replay exceeds 4096 MB; use eight parts.
- `audit_lean.py` does not see unused `public import` lines; run `src/m7_check_modules.py`. Six Lean processes at once again gave a false "failed to read file" error in the audit; three are fine.

## Step 16: k = 2 window, Channels 16 and 17
- RESOLVED (exact, not refereed): k = 2 holds for n = 3..37 and fails for every n >= 50. Open: 38..49. Do not search for certificates at n >= 50.
- The cut P <= 2I at Level 3 is too weak even at n = 29. Use the n-dependent sharp constant sqrt((sqrt n+1)/2); it is tight up to n = 37 and fails at 38. Level 4 with the cut is loose from n = 45.
- Violations near n = 50 are about 1e-10, so SLSQP or Adam on the ratio reports "no counterexample". Use the second-order form (`src/wv_k2_second_order.py`), deflate the rotation of phi (exact null vector) and impose T_12 = 0.
- `center()` returns t = 0.0 on solver failure. Randomising the moment scaling fixes it in seconds (`wv_k2_cut_cert.py n seed`); accept only by the exact test.
- Theorem L extraction from an SDP optimum is ill-conditioned; average with moments of genuine random tuples first.

## Step 17: referee of step 16, and m = 8 probe
- RESOLVED: all step 16 claims pass an independent audit (`src/s16_referee_verify.py`, 122 checks, 8 s). The Theorem C family needs r >= 2, and complex phases for odd r.
- For all n >= 52 use x = 9/(m+8), i.e. v_b = e_b + (2/m) 1, N = 2, q = 1/2000, p = 2n * 1001/1000. No limit argument is needed. Do not formalise a dense n = 52 or n = 100 matrix.
- m = 8: pruned L9 basis P0 (injective words <= 4, max block 30) is tight numerically at (8,14) lower and (8,11) upper. Scale moments by n^-(word length); n^-(number of letters) stalls at 1e-3.
- Using one tableau placement per feature instead of all is wrong for shapes with unequal columns, e.g. (2,1). Keep the self-test in `m8_pruned_l9_probe.py`.

## Step 18: WeakVarK2 in Lean, and uniform m = 8 certificates
- RESOLVED: `WeakVarK2.target_proof` (k = 2 fails for all n >= 52, d >= n - 1). Statement frozen, hash in `weakvark2_statement_sha256.txt`. Work with the frame `a phi phi^T + b I + c J` and one lemma for the sum of conjugates; no dense matrix is needed.
- RESOLVED (exact, own verifier, not refereed): m = 8 lower side holds iff n >= 14, upper side iff n >= 11 (`m8_p0_uniform_cert_{L,U}.json`). Degree 1 in 1/n with 14 bits is enough on both sides; no need for P1 or for Zhong's range n >= 32.
- `Replay.lean` on a Mathlib-heavy module can exceed 4096 MB when two modules share a process ("failed to read file"). One module per process works.
- The lower witness at (8,13) needs kappa to 3 digits (359/1000); with 2 digits (7/20) the value is only -0.976.
- PSD check without Young tableaux: use mean-zero functions of j letters and Moebius inversion over partial matchings; five polynomial matrices of size <= 54 (see `m8_p0_verify_uniform.py`).

## Step 20: m = 8 referee round 2
- RESOLVED: `m8_p0_uniform_cert_{L,U}.json` and all nine m = 8 witnesses pass a second audit (`src/m8_referee_r2_verify.py`, 347 checks, 19 s).
- The stored `num`/denominator is the kernel value K(u,v) itself. Do not add a weight n^L/(n)_#: it agrees on one-letter words only, and the blocks stay positive with the wrong weight, so only the identity exposes the mistake.
- With features averaged over free letters, direct expansion works: L in s = n - 14 without multiplier; U in s = n - 11 (multiplier n for Ak_1, Ak_2); U:Ak_0 needs n = 11..14 one by one, then s = n - 15.

## Step 21: unified paper and articles
- PRIOR ART: two-sided thresholds for m = 4..7, n0^-(m) >= ceil(1/(1-cos(pi/m))) and n >= csc^2(pi/(2m)) were announced by others in 2026 (Eriksson, an anonymous Zenodo record, de Vries). Do not call them new. Not found elsewhere by keyword search: (7,8) upper failure, m = 8, the S^(n-2,2) upper bound, the k = 2 results.
- In Albar-Junge-Zhao (arXiv:1803.02435) `d` is the number of factors, not the matrix dimension.
- Remark rem:L8 needs m <= 2r+1, so it does not apply to m = 8 at order 3. The paper now argues directly.
- `audit_lean.py --mod-name RechtRe7` does not read `RechtRe_unified_zh.md`; its empty warning list is vacuous. Call `check_article_hygiene(dir, "RechtRe_unified")` as well.

## Step 24: k = 2 classified (holds iff n <= 38)
- RESOLVED: n = 38 holds (`s24_k2_cert_n38.json`, checked by `src/s24_k2_verify38.py`); n = 39..49 audited (`src/s24_k2_pair_referee.py`); one formula for 39 <= n <= 9834496 (`src/s24_k2_uniform_pairs.py`). Do not search k = 2 at any n again.
- Level 3 with both Lemma K cuts is infeasible at n = 38 (margin -4.8e-3, solver status Solved). Level 4 with P <= cn is feasible.
- `cert_lib.center` gives NumericalError at Level 4. Solve the dual margin problem instead (min tgt.m with M_b(m) >= 0 and trace 1; `s24_k2_l4.py`). Do not repair 2788 equations p-adically: store kernel values K(u,v) and fix word by word, longest words first (`s24_k2_round38.py`, seconds).
- Second-order search: finite differences give a false negative value of about -2e-3 along the gauge direction. Use truncated polynomials. With T22 < n^2 the condition T12 = 0 already fixes the gauge; do not also set g2 = 0.
- The uniform formula fails from about n = 10^8 (T22 overtakes T11). Its polynomials have degree 800, so for Lean use the rational witnesses for n = 39..51 and `WeakVarK2` for n >= 52.

## Step 30: m = 8 in Lean (`RechtRe8`, `RechtReP0Core`)
- "(kernel) excessive memory consumption" in the generated `decide +kernel` modules came from checking theorems in parallel. `set_option Elab.async false` keeps each module below about 3 GB; raising the limit to 6000 MB did not help.
- Unifying `us ++ vs` with `rgsFrom ...` in the frame assembly times out. Pass the list equality as a separate `by decide +kernel` argument.
- An import-removal trial that fails with "Unknown option linter..." or "unknown tactic" does not show that the import is needed. Repeat it with `Mathlib.Tactic` in a scratch copy.

## Step 33: general-m upper-side bound in Lean (`UpperBoundFactor3`)
- RESOLVED: `UpperBoundFactor3.target_proof` (upper bound fails for m >= 7, m <= n < 3/(1 - cos(2 pi/m)), d >= n(n-1)/2). Statement frozen, hash in `s33_upperfactor3_sha256.txt`.
- Do not expand vectors in the w_lk. Track only the entries at unused indices; they are constant, and the recursion closes on (s, t) with c = 1 - kappa^2 t.
- With `open Matrix`, `one_mul`, `mul_one` and `Finset.sum_mul` fail on non-square matrices; use `Matrix.one_mul`, `Matrix.mul_one`, `Matrix.sum_mul`. The Schur complement lemma is `PosDef.fromBlocks₂₂`, not `PosSemidef.fromBlocks₂₂` as the Mathlib docstring says.
- An import trial that substitutes `Mathlib.Tactic` is uninformative for trigonometry, since `Mathlib.Tactic` imports it.

## Step 36: k = 2 positive side in Lean (`WeakVarK2Pos`)
- RESOLVED: `WeakVarK2Pos.target_proof` (k = 2 holds for 2 <= n <= 38, all d; for d >= 1 + n(n-1) it holds iff n <= 38). Statement frozen, hash in `s36_weakvark2pos_sha256.txt`.
- No table of kernel values is needed: each pair of words occurs in the coefficient of one word only, so `coefZ` evaluates the families directly. This keeps the Lean source at 0.3 MB.
- Weight chunks of `decide +kernel` by words x cuts, not by words: short words have up to five cuts, and a chunk of 160 words of length <= 6 exceeded 4096 MB. With 100 word-cuts per theorem a module needs about 1.2 GB and 10 s. Build with `LEAN_NUM_THREADS=8`.
- Lemmas `PosForm.add` declared in another namespace do not give dot notation on `RechtReL7Core.PosForm`. A line break before `+kernel` is a syntax error.
- With other Lean processes running, `audit_lean.py` again reported a false "failed to read file". Run it alone.

## Step 39: failure for all k >= 61 and for all k >= 2 at large n in Lean (`WeakVarAllK`)
- RESOLVED: `WeakVarAllK.target_proof`. Statement frozen, hash in `s39_weakvarallk_sha256.txt`.
- The step 37 staging copy of `TwoSign.lean` had never compiled (last rewrite failed). Build staged files before relying on them.
- All rows n = 140..285 in one `decide +kernel` exceeded 4096 MB. Chunks of 16 rows with `Elab.async false` stay below the limit. For 61 <= k <= 86 one pass per n decides all k, so no list of pairs (n, k) is needed.
- Hop chain: with b = 4/5, g_i = 1/(64 i^2) and jump weight 2^-18 one integer recursion covers k = 2..60 (weights at most 0.843). At k = 60 the condition on 2^(31k) has 1 bit of slack, so changing these constants breaks it.
- `Function.Injective t` picks up different decidability instances for `α ⊕ γ` and for a general type. Put the sum over injective words into a definition (`injSum`) and state the unfolding lemma for any instance.
- `push_cast` evaluates numeric powers such as `2 ^ 18` and then no longer matches; use `rwa [Nat.cast_pow, Nat.cast_ofNat]`.

## Step 40: seal of the paper, README and articles
- RESOLVED: `src/check_unified_paper.py` (242 checks) covers the paper, `README.md`, `paper/SPLIT_PLAN.md` and the Chinese article; `src/s40_negative_controls.py` plants 12 errors, all rejected.
- eq subsol is an equality at r = 0: a float test needs a rounding tolerance. It is not an error in the paper.
- `s39_check.json` reports FAIL only for the import trial of `Mathlib.Tactic.Linarith` in `Urn.lean` ("unknown tactic"). That trial is uninformative (see step 30); build, audit and axioms pass.
- A clone is complete only with the untracked files listed in `step40_seal_report.md`; `AutoMath.lean` imports `AutoMath.RechtReP0Core`, whose root file had never been committed.
