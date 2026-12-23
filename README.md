# The Recht–Ré inequalities for short products

Exact thresholds and counterexamples for the two inequalities conjectured by Recht and Ré ([arXiv:1202.4184](https://arxiv.org/abs/1202.4184)), with Lean 4 formalizations and exact rational certificates.

For complex positive semidefinite `d × d` matrices `A₁, …, Aₙ`, the **first inequality** is

$$
\Bigl\|\frac{1}{n(n-1)\cdots(n-m+1)}\sum_{i_1,\dots,i_m\ \text{distinct}}A_{i_1}\cdots A_{i_m}\Bigr\|\le\Bigl\|\frac1n\sum_iA_i\Bigr\|^m .
$$

The **symmetrized inequality** compares the averages of `A_{i_k}⋯A_{i_1}A_{i_1}⋯A_{i_k}` over distinct and over all index tuples. Both are false in general.

## Results

First inequality, for all `d` at once. "Upper" is the bound `W ⪯ I` alone, in the normalization `ΣAᵢ ⪯ nI`.

| `m` | holds iff (`n ≥ m`) | upper bound holds iff | verification |
|---|---|---|---|
| 4 | `n ≥ 4` | `n ≥ 4` | Lean |
| 5 | `n ≥ 6` | `n ≥ 5` | Lean |
| 6 | `n ≥ 8` | `n ≥ 7` | Lean |
| 7 | `n ≥ 11` | `n ≥ 9` | Lean |
| 8 | `n ≥ 14` | `n ≥ 11` | Lean |

Symmetrized inequality:

| `k` | statement | verification |
|---|---|---|
| 2 | holds for `2 ≤ n ≤ 38`, all `d` | Lean |
| 2 | fails for `n ≥ 39`, `d ≥ 1 + n(n - 1)`; for `n ≥ 52` already for `d ≥ n - 1` | Lean |
| 2 | fails for `n = 50, 51` already for `d ≥ 50` | exact rational arithmetic |
| 3 | holds for `3 ≤ n ≤ 77`, all `d` | exact rational certificates, **not** formalized |
| 3 | fails for `n ≥ 12888`, `d ≥ 8176` | exact rational arithmetic, **not** formalized |
| 4, 5, 6 | fails at `n = 6205739`, `4822582619`, `5503601250000` | exact rational arithmetic, **not** formalized |
| `≥ 7` | fails for `k ≤ n ≤ 2k - 7`, `d ≥ n` | Lean |
| `k ≤ n` | fails for `n ≥ 33`, `5n ≤ 12k - 110`, `d ≥ n` | Lean |
| `≥ 61` | fails for all `n ≥ k`, `d ≥ n`; already for `d ≥ 3` if `k ≥ 95` and `12k < 5n + 110`, or `k ≤ 94` and `22k < 9n + 84` | Lean |
| `≥ 2` | fails for all `n, d ≥ 2^(31k)` | Lean |

So for `k = 2` the inequality holds in all dimensions if and only if `n ≤ 38`, and for `k ≥ 61` it never holds in all dimensions. For `3 ≤ k ≤ 60` at most finitely many `n` remain open for each `k`; for `k = 3` these are `78 ≤ n ≤ 12887`. The Lean statements about the symmetrized inequality are for real matrices. Failures carry over to complex matrices, and so does validity for all `d`, because a complex `d × d` matrix can be replaced by a real `2d × 2d` one.

For the first inequality and general `m`, the upper bound fails for `m ≥ 7` and `m ≤ n < 3/(1 - cos(2π/m))`; this is formalized. The lower bound for general `m`, the order `n^(-3/2)` of the extremal constant for `k = 2`, and the sharpness of the constant `(√n + 1)/2` in the lemma behind it are proved in the paper and are not formalized.

### Attribution

The two-sided thresholds for `m = 4, 5, 6, 7` were announced earlier by other authors in 2026, and we do not claim priority for them. AIRR entries below are working papers that the archive marks as not yet screened and not peer reviewed.

- **Zhong**, *Frontiers in Applied Mathematics* 2 (2026), 25–48, [doi:10.3934/fam.2026008](https://doi.org/10.3934/fam.2026008) ([arXiv:2610.04874](https://arxiv.org/abs/2610.04874)): validity for `n ≥ 2⌈m/2⌉²`, and the equivariant family with constant `2/π²`. Formalized in Lean for real matrices in [`lowrank/noncommutative-amgm-lean`](https://github.com/lowrank/noncommutative-amgm-lean) (November 17, 2026).
- **Eriksson**, [ARR-2026-361KBXV4HJ99VSD5](https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/) (dated December 8, deposited December 9, 2026; [repository](https://github.com/lluiseriksson/recht-re-degree-6-7-upper-refutation)): two-sided thresholds 8 for `m = 6` and 11 for `m = 7`, lower-bound failure for `m = 8`, `n ≤ 13`, upper bound for `m = 6`, `n ≥ 7` and `m = 7`, `n ≥ 9`, and failure of the lower bound for `m ≥ 5`, `m ≤ n < 1/(1 - cos(π/m))`. It uses 65 certificates, one for each `n` and sign, checked in Python, and Zhong's theorem for larger `n`. The certificates here are uniform in `n` and do not use Zhong's theorem.
- **Eriksson**, [ARR-2026-00KMYD0W1K9MWAVD](https://airr.science/papers/ARR-2026-00KMYD0W1K9MWAVD/) (December 8, 2026): validity for `n ≥ csc²(π/(2m))`.
- **Albar, Junge and Zhao**, [arXiv:1803.02435](https://arxiv.org/abs/1803.02435): the operator-order version of the symmetrized inequality fails for `k = 3`, and a related inequality that compares with the power of the mean.
- **Lean4Human**, [formal statement](https://github.com/lean4human/L4H-20261211-202305-0BBF-RechtReQuadraticMatrixProductMean) of the symmetrized inequality, posted as an open question (December 11, 2026).

New to our knowledge as of December 22, 2026:

- `m = 8`: the thresholds 14 (two-sided) and 11 (upper bound), with upper-bound failures at `n = 9, 10`. This answers the question in the first Eriksson paper whether the threshold is 14.
- `m = 7`: failure of the upper bound at `n = 8`, stated as open in that paper, so the upper threshold is 9.
- Failure of the upper bound for `m ≥ 7`, `m ≤ n < 3/(1 - cos(2π/m))`, three times the earlier bound. This answers Open Problem 4 of that paper in the negative.
- Symmetrized inequality: the failures at `(k, n) = (7, 7), (8, 8), (8, 9)`, and for `k = 2` the failure for `n ≥ 39`, the validity for `3 ≤ n ≤ 38`, the order `n^(-3/2)` and the sharp constant `(√n + 1)/2`.

Section 1.6 of the paper lists prior and concurrent work statement by statement. The search behind it was by keyword and not exhaustive. It was made before the results for general `k` (all rows of the second table except those for `k = 2`) and was not repeated for them, so we make no statement about priority for those rows, apart from the pairs listed above. The matrices behind the rows `k ≥ 7` and `k ≤ n` are those of De Sa (NeurIPS 2020).

## Read more

- Paper: [`paper/recht_re_unified.tex`](paper/recht_re_unified.tex), bibliography [`paper/recht-re.bib`](paper/recht-re.bib)
- Plan for splitting the paper into two submissions: [`paper/SPLIT_PLAN.md`](paper/SPLIT_PLAN.md)
- Article in Chinese: [`articles/RechtRe_unified_zh.md`](articles/RechtRe_unified_zh.md)
- The case `m = 4` alone: [`paper/recht_re_m4.tex`](paper/recht_re_m4.tex), articles in [English](articles/RechtRe4.md) and [Chinese](articles/RechtRe4_zh.md)

## Lean targets

Lean and Mathlib `v4.36.0`. Every main theorem is free of `sorry` and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The norm is `Matrix.Norms.L2Operator`. Each directory has a `Statement.lean` with the statement `TargetProp` and a `Solution.lean` with the theorem `target_proof`.

<!-- BEGIN GENERATED modules (src/s40_module_tables.py) -->
| Directory | Main theorem | Files |
|---|---|---|
| `AutoMath/RechtRe4` | `m = 4`: holds for `n ≥ 4` | 9 |
| `AutoMath/RechtRe5` | `m = 5`: holds for `n ≥ 6`, fails for `n = 5`, `d ≥ 2` | 13 |
| `AutoMath/RechtRe5Upper` | `m = 5`: the upper bound holds at `n = 5` | 3 |
| `AutoMath/RechtRe6` | `m = 6`: both one-sided thresholds and the failures at `n = 6, 7` | 168 |
| `AutoMath/RechtRe7` | `m = 7`: both one-sided thresholds and the failures at `n = 7, …, 10` | 173 |
| `AutoMath/RechtRe8` | `m = 8`: both one-sided thresholds and the failures at `n = 8, …, 13` | 429 |
| `AutoMath/UpperBoundFactor3` | upper bound fails for `m ≥ 7`, `m ≤ n < 3/(1 - cos(2π/m))`, `d ≥ n(n-1)/2` | 5 |
| `AutoMath/WeakVar77` | symmetrized inequality fails for `k = n = 7`, `d ≥ 7` | 2 |
| `AutoMath/WeakVarK2` | symmetrized inequality fails for `k = 2`, `n ≥ 52`, `d ≥ n - 1` | 2 |
| `AutoMath/WeakVarK2Sharp` | symmetrized inequality fails for `k = 2`, `n ≥ 39`, `d ≥ 1 + n(n-1)`; `LemmaK.lean` | 9 |
| `AutoMath/WeakVarK2Pos` | symmetrized inequality for `k = 2` holds for `2 ≤ n ≤ 38`; iff for `d ≥ 1 + n(n-1)` | 58 |
| `AutoMath/WeakVarSmallBand` | symmetrized inequality fails for `k` comparable to `n` (three ranges) | 7 |
| `AutoMath/WeakVarAllK` | symmetrized inequality fails for all `n ≥ k ≥ 61`, and for all `k ≥ 2`, `n, d ≥ 2^(31k)` | 20 |

Two shared cores have no main theorem of their own:

| Directory | Content | Files |
|---|---|---|
| `AutoMath/RechtReL7Core` | pattern sums, frame identities and the integer positivity check | 14 |
| `AutoMath/RechtReP0Core` | certificates on words without repeated letters | 7 |

SHA-256 digests of the formal statements:

| File | SHA-256 |
|---|---|
| `AutoMath/RechtRe4/Statement.lean` | `8fdd6efbdf0f7f79e9a596b4536aed1b83b185560712e0c0f3cd7e1a4d935dd9` |
| `AutoMath/RechtRe5/Statement.lean` | `354b5d69189896e00bb2167a9936722d48ccec6dde507fe23fa801ac833a99af` |
| `AutoMath/RechtRe5Upper/Statement.lean` | `08d6b28447d70f90837fd10c9b1406fad33e0e86f6161bae192d432ac922e111` |
| `AutoMath/RechtRe6/Statement.lean` | `ef333f82ff755fd54aabf1183ca31f5a5d6f273475157dc6438d22f3056fb6f8` |
| `AutoMath/RechtRe7/Statement.lean` | `a3464978f664c1f9d8b75f88d866dffcad54d7fcd03661e887b08d88ded6c49c` |
| `AutoMath/RechtRe8/Statement.lean` | `e58becff99f19927428abdc02f54750c686e3de1041b80869f1ce8f9ac592569` |
| `AutoMath/UpperBoundFactor3/Statement.lean` | `d74f30418de67c57c726cecf9578b88692fa6c795408a84e58dc99baafcaa47d` |
| `AutoMath/WeakVar77/Statement.lean` | `cd869fe15109d505f58f49d85d3112b89ededfb68b9090416987ec3866aa9f24` |
| `AutoMath/WeakVarK2/Statement.lean` | `bf9871984621c0945364fcdd78dcd5eb6bc4d54f33e55f2004a7a200047fa619` |
| `AutoMath/WeakVarK2Sharp/Statement.lean` | `710af3d3b25dd5b00d9efe1f961cf1863fe3f10126a53ea3db9dae3755c123cb` |
| `AutoMath/WeakVarK2Pos/Statement.lean` | `1eee393002a5c4ac9119c0a3bc7c07448b9f079c10e3c184f51a7ea2c3c09a13` |
| `AutoMath/WeakVarSmallBand/Statement.lean` | `8f325e59e8ca2137baa1a1d85d463538c0c8b7f557af515a1ba90d9f753dae23` |
| `AutoMath/WeakVarAllK/Statement.lean` | `df117fea6211398b849f9f697f0865787ded98a5dc0069d873d2edb7dc42d126` |
<!-- END GENERATED modules -->

The tables above are written by `python src/s40_module_tables.py`, which counts the files and computes the digests from the sources. The digests are for files with LF line endings, as stored in the repository; a checkout that converts line endings changes them.

## Reproduce

**Lean.** Requires [elan](https://github.com/leanprover/elan).

```sh
lake exe cache get
lake build
```

**Audit of one target** (statement digest, forbidden tokens, axioms, linter).

```sh
python scripts/audit_lean.py --mode full --strict-lint --lean-root . \
  --mod-name RechtRe7 \
  --stmt-hash "$(sha256sum AutoMath/RechtRe7/Statement.lean | cut -d' ' -f1)" \
  --out-json workspace/audit_RechtRe7.json
```

**Exact certificates.** Requires Python 3 with `numpy` and `sympy`. These programs also cover results that are formalized, as a check that does not depend on Lean. Each command exits with code 0 on success. `src/m5_n5_upper_cert.py` and `src/wv_k2_check_json.py` contain the absolute path `D:\AutoMath\recht_re4`; change it if the repository is elsewhere.

```sh
# m = 8: identity, positivity for all n in range, counterexamples (two programs without shared code)
python src/m8_referee_r1_verify.py
python src/m8_referee_r2_verify.py

# m = n = 5, upper bound
python src/m5_n5_upper_cert.py verify

# symmetrized inequality, k = 2: the two certificates for 2 <= n <= 37 and n = 38
python src/s31_k2_pos_verify.py

# symmetrized inequality, k = 2: separate certificates for 3 <= n <= 28 and 29 <= n <= 37
for f in workspace/wv_k2_cert_n*.json;     do python src/wv_verify_cert.py "$f"    || exit 1; done
for f in workspace/s16_k2_cutcert_n*.json; do python src/wv_verify_cutcert.py "$f" || exit 1; done

# symmetrized inequality, k = 2: counterexamples for n = 50 and n = 51
python src/wv_k2_check_json.py 50 1
python src/wv_k2_check_json.py 51 2

# second program for m = n = 5, k = 2 with n >= 29, and further counterexamples
python src/s16_referee_verify.py

# symmetrized inequality, k = 3: certificates for 3 <= n <= 77, failure for all n >= 12888
python src/s34_referee_k3_and_witnesses.py cert $(seq 3 77)
python src/s32_k3_all_n.py

# symmetrized inequality, k = 3, 4, 5, 6: counterexamples
python src/s32_weakvar_k_verify.py

# symmetrized inequality, general k: a second check of the proofs that are formalized in Lean
python src/s34_referee_thmA.py
python src/s34_referee_thmB.py
python src/s36_duet_chanC_verify.py

# numbers, digests, file counts, axioms, citations, references and links in the paper, this file and the Chinese article
python src/check_unified_paper.py
# the same program must fail when one error is planted
python src/s40_negative_controls.py
```
