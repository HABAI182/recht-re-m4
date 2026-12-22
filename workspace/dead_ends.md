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
