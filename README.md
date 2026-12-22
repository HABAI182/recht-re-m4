# The Recht–Ré inequalities for short products

Exact thresholds for the two inequalities conjectured by Recht and Ré ([arXiv:1202.4184](https://arxiv.org/abs/1202.4184)), with Lean 4 formalizations and exact rational certificates.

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
| 5 | `n ≥ 6` | `n ≥ 5` | Lean; upper bound at `n = 5` by exact rational certificate |
| 6 | `n ≥ 8` | `n ≥ 7` | Lean |
| 7 | `n ≥ 11` | `n ≥ 9` | Lean |
| 8 | `n ≥ 14` | `n ≥ 11` | exact rational certificates, **not** formalized |

Symmetrized inequality:

| `k` | statement | verification |
|---|---|---|
| 7 | fails for `n = 7`, `d ≥ 7` | Lean |
| 8 | fails for `n = 8` and `n = 9` | exact rational arithmetic |
| 2 | holds for `3 ≤ n ≤ 37` | exact rational certificates and a lemma proved in the paper |
| 2 | open for `38 ≤ n ≤ 49` | |
| 2 | fails for `n = 50, 51` | exact rational arithmetic |
| 2 | fails for all `n ≥ 52`, `d ≥ n - 1` | Lean |

The paper also proves that the upper bound fails for `m ≥ 7` and `m ≤ n < 3/(1 - cos(2π/m))`, and that the extremal constant for `k = 2` has order `n^(-3/2)`. These proofs are not formalized.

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
- Symmetrized inequality: the failures at `(k, n) = (7, 7), (8, 8), (8, 9)`, and for `k = 2` the failure for `n ≥ 50`, the certificates for `3 ≤ n ≤ 37`, the order `n^(-3/2)` and the sharp constant `(√n + 1)/2`.

Section 1.6 of the paper lists prior and concurrent work statement by statement. The search behind it was by keyword and not exhaustive.

## Read more

- Paper: [`paper/recht_re_unified.tex`](paper/recht_re_unified.tex), bibliography [`paper/recht-re.bib`](paper/recht-re.bib)
- Article in Chinese: [`articles/RechtRe_unified_zh.md`](articles/RechtRe_unified_zh.md)
- The case `m = 4` alone: [`paper/recht_re_m4.tex`](paper/recht_re_m4.tex), articles in [English](articles/RechtRe4.md) and [Chinese](articles/RechtRe4_zh.md)

## Lean targets

Lean and Mathlib `v4.36.0`. Every main theorem is free of `sorry` and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The norm is `Matrix.Norms.L2Operator`. Each directory has a `Statement.lean` with the statement `TargetProp` and a `Solution.lean` with the theorem `target_proof`.

| Directory | Main theorem | Files |
|---|---|---|
| `AutoMath/RechtRe4` | `m = 4`: holds for `n ≥ 4` | 9 |
| `AutoMath/RechtRe5` | `m = 5`: holds for `n ≥ 6`, fails for `n = 5`, `d ≥ 2` | 13 |
| `AutoMath/RechtRe6` | `m = 6`: both one-sided thresholds and the failures at `n = 6, 7` | 168 |
| `AutoMath/RechtRe7` | `m = 7`: both one-sided thresholds and the failures at `n = 7, …, 10` | 173 |
| `AutoMath/WeakVar77` | symmetrized inequality fails for `k = n = 7`, `d ≥ 7` | 2 |
| `AutoMath/WeakVarK2` | symmetrized inequality fails for `k = 2`, `n ≥ 52`, `d ≥ n - 1` | 2 |

`RechtRe6` and `RechtRe7` share the 14 files of `RechtReL7Core`.

## Reproduce

**Lean.** Requires [elan](https://github.com/leanprover/elan).

```sh
lake exe cache get
lake build
```

**Audit of one target** (statement digest, forbidden tokens, axioms, linter). Take the digest from `sha256sum AutoMath/<target>/Statement.lean`.

```sh
python scripts/audit_lean.py --mode full --strict-lint --lean-root . \
  --mod-name RechtRe7 \
  --stmt-hash a3464978f664c1f9d8b75f88d866dffcad54d7fcd03661e887b08d88ded6c49c \
  --out-json workspace/audit_RechtRe7.json
```

**Exact certificates.** Requires Python 3 with `numpy` and `sympy`. Each command exits with code 0 on success. `src/m5_n5_upper_cert.py` and `src/wv_k2_check_json.py` contain the absolute path `D:\AutoMath\recht_re4`; change it if the repository is elsewhere.

```sh
# m = 8: identity, positivity for all n in range, counterexamples (two programs without shared code)
python src/m8_referee_r1_verify.py
python src/m8_referee_r2_verify.py

# m = n = 5, upper bound
python src/m5_n5_upper_cert.py verify

# symmetrized inequality, k = 2: certificates for 3 <= n <= 28 and 29 <= n <= 37
for f in workspace/wv_k2_cert_n*.json;     do python src/wv_verify_cert.py "$f"    || exit 1; done
for f in workspace/s16_k2_cutcert_n*.json; do python src/wv_verify_cutcert.py "$f" || exit 1; done

# symmetrized inequality, k = 2: counterexamples for n = 50 and n = 51
python src/wv_k2_check_json.py 50 1
python src/wv_k2_check_json.py 51 2

# second program for m = n = 5, k = 2 with n >= 29, and further counterexamples
python src/s16_referee_verify.py

# every number printed in the paper, citations and references
python src/check_unified_paper.py
```
