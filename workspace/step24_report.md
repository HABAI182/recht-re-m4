# Step 24: the case k = 2 of the second Recht-Re inequality is completely classified

Setting: `W = sum_{a != b} A_b A_a^2 A_b`, `T = sum_{a,b} A_b A_a^2 A_b`. The inequality for n matrices is `lam_max(W) <= (1-1/n) lam_max(T)`.

**Result.** The inequality holds for all PSD n-tuples in every dimension if and only if n <= 38.

| Range | Status | Evidence |
|---|---|---|
| 3..28 | holds | exact Level 3 certificates (earlier steps), re-verified today |
| 29..37 | holds | exact Level 3 + Lemma K certificates (step 16, refereed in step 17), re-verified today |
| **38** | **holds (new)** | exact Level 4 + Lemma K certificate `s24_k2_cert_n38.json` |
| 39..49 | fails, d >= 1+n(n-1) | step 23 witnesses, audited independently today |
| **39..9834496** | **fails, d >= 1+n(n-1) (new)** | one explicit formula in n^(1/4), exact polynomial proof |
| 50, 51 | fails, d >= 50 | step 16 witnesses |
| >= 52 | fails, d >= n-1 | Lean theorem `AutoMath.WeakVarK2.target_proof` |

n = 2 is covered by the earlier proof. The smallest dimension in which the inequality fails is not determined for 39 <= n <= 51.
Nothing in this step is in Lean. n = 38 and the one-formula family were checked only by programs written in this session.

## Mission 1: audit of n = 39..49 (PASS)
`src/s24_k2_pair_referee.py`: standard library only, no project imports. It uses no reduced formula: it applies A_a, P, T, Q to full vectors in exact integers.
- P, T, Q agree with explicit dense matrices in every entry at n = 5, 6, 7 (d = 21, 31, 43); W is also rebuilt from its definition at n = 5, 6.
- For each n: `mu - T > 0` on (n), (n-1,1), (n-2,2), (n-2,1,1) by exact LDL^T, and the strict inequality for psi. Excess from 1.30e-7 (n = 39) to 7.11e-6 (n = 46).
- Two wrong inputs (mu lowered by 0.1 percent; n = 30 in place of 39) are rejected.

## Mission 2: n = 38 holds
- Second-order test near the extremal point: the smallest value is +2.4e-3 at n = 38 and -4.7e-3 at n = 39, the same for every enlargement of the module tried in step 23. This pointed to the positive side; no new enlargement (ordered triples, broken symmetry) was tried here.
- Level 3 with the cuts P <= cn and P - A_k^2 <= c'n: margin -4.8e-3 at n = 38 (solver status Solved), +5.5e-3 at n = 37. So Level 3 is not enough at 38, even with the extra cut. This is numerical.
- **Level 4 with P <= cn: strictly feasible.** The certificate is
  `n(n-1) - W = sum K0(u,v) u*v + sum_k K_A(u,v;k) u*A_k v + sum K_T(u,v) u*(n^2-T)v + sum K_P(u,v) u*(cn-P)v`, words of length <= 4, 3, 2, 3, c = 189267193/10^8.
- It uses Lemma K, `lam_max(P)^2 <= ((sqrt n+1)/2) lam_max(T)`, which is a hand proof (refereed in step 17).
- `src/s24_k2_verify38.py` (standard library only) checks all 5296 word patterns of length <= 8, positivity of all kernels on 14 levels by exact elimination, the dimension count, and that n = 39 and a change of one entry by 2^-100 are rejected. About 5 s.

## Mission 3: one formula for the negative side
`src/s24_k2_uniform_pairs.py`. With t = n^(1/4):
- `w_ac = sigma (e_ac + p1 row_c + p2 (row_a + col_c - 2 e_ac) + p3 (col_a - e_ca))`, where row_a is the indicator of the pairs (a,.) and col_a of the pairs (.,a);
- `p1 = 1.053/t^3`, `p2 = -1/(0.932 t^4 + 18.822 t^2)`, `p3 = -(1.046 - 0.397/t)/t^4`, `sigma^2 = t^2/(2.437 + 0.246 t - 2.167/t)`;
- g = phi + X/E, X in the kernel of the linear part of <phi,T1>, E = 10^42 t^53.
All conditions are nine polynomial inequalities in t of degree <= 800. They are proved on 2.498 <= t <= 56 by Descartes' rule in exact integers. Extending the interval to n = 33 or to n = 1.5e8 is rejected.

**Not achieved:** the formula is not valid for all n. It fails from about n = 10^8 on, because T_22 overtakes T_11. The negative side therefore needs this family for n <= 51 and the Lean family for n >= 52. That is two families instead of the earlier four groups.
No simpler pattern was found: every 3-parameter pattern tried for w fails at n = 39 (numerical).

## Lean plan (`WeakVarK2Sharp`, not started)
1. **39 <= n <= 51.** The degree-800 polynomials are not suitable for Lean. Use the rational witnesses instead: one lemma for general n giving the action of A_a on S_n-types (the ten numbers g, w), then 13 rational checks of 2x2 minors. Witnesses in this model for n = 50, 51 follow from the same formula by rounding.
2. **n >= 52** is already proved; combine by cases, with d >= 1+n(n-1).
3. **Positive side, n = 3..38.** Lemma K must be formalised first (n >= 29). Then either 36 certificates through the block machinery of `RechtReL7Core`, or a certificate polynomial in n, as for m = 6, 7, 8. The kernel format of the n = 38 file avoids Young tableaux and needs no linear solve. The Level 4 margin at n <= 37 was not tested.

## Files
Verifiers: `src/s24_k2_pair_referee.py`, `src/s24_k2_verify38.py`, `src/s24_k2_uniform_pairs.py` (with `_alg.py`).
Generators for n = 38: `src/s24_k2_cert38.py`, `_scal.py`, `_l4.py`, `_pairblocks.py`, `_round38.py`.
