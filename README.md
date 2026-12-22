# The Recht–Ré inequality for products of four matrices

A proof, formalized in Lean 4, of the first Recht–Ré inequality ([arXiv:1202.4184](https://arxiv.org/abs/1202.4184)) for products of length 4.

**Theorem.** For all `n ≥ 4`, all `d ≥ 1` and all complex Hermitian positive semidefinite `d × d` matrices `A₁, …, Aₙ`,

$$
\Bigl\|\frac{1}{n(n-1)(n-2)(n-3)}\sum_{i,j,k,l\ \text{distinct}}A_iA_jA_kA_l\Bigr\|\le\Bigl\|\Bigl(\frac1n\sum_iA_i\Bigr)^4\Bigr\|
$$

in the operator norm. The Lean proof has no `sorry` and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Scope

- The second inequality of Recht and Ré (degree 8 for products of length 4) is **not** proved here.
- For `n ≥ 7` the inequality was already known from Zhong ([arXiv:2610.04874](https://arxiv.org/abs/2610.04874)). For `n = 4, 5` there was numerical evidence by Lai and Lim ([arXiv:2006.01510](https://arxiv.org/abs/2006.01510)). This proof covers all `n ≥ 4` with one certificate.
- The paper also proves the inequality in unital C\*-algebras. That version is not formalized.

## Read more

- Paper: [`paper/recht_re_m4.tex`](paper/recht_re_m4.tex), bibliography [`paper/references.bib`](paper/references.bib)
- Article in English: [`articles/RechtRe4.md`](articles/RechtRe4.md)
- Article in Chinese: [`articles/RechtRe4_zh.md`](articles/RechtRe4_zh.md)

## Lean modules

All files are in `AutoMath/RechtRe4/`.

| File | Content |
|---|---|
| `Statement.lean` | The sum over distinct quadruples, the statement `TargetProp`, the norm and term-count checks, and a noncommuting example satisfying the hypotheses |
| `Certificate.lean` | The exact Gram matrix entries for the upper bound (`certU`) and the lower bound (`certL`) |
| `SumIdentities.lean` | Sums over distinct indices: centering, projection of pairs, inclusion–exclusion for quadruples |
| `Blocks.lean` | The blocks of the certificate, split by word length |
| `UpperWords.lean` | Coefficient identities for the upper bound, for symbolic `n` |
| `LowerWords.lean` | Coefficient identities for the lower bound, for symbolic `n` |
| `AlgebraicIdentity.lean` | The full noncommutative identity for both signs, in any real algebra |
| `Positivity.lean` | Rank-one decompositions of the Gram matrices with weights nonnegative for `n = s + 4`, `s ≥ 0` |
| `Solution.lean` | Positivity of the blocks, the norm bound, scaling, and the main theorem `target_proof` |

`AutoMath.lean` imports `Statement` and `Solution`.

## Reproduce

**Lean.** Requires [elan](https://github.com/leanprover/elan). The toolchain is `leanprover/lean4:v4.36.0` and Mathlib is pinned to `v4.36.0`.

```sh
lake exe cache get
lake build
```

**Exact certificate checks.** Requires Python 3 with `sympy` and `numpy`. Each command exits with code 0 on success.

```sh
mkdir -p workspace/logs            # the scripts write their logs here
python src/check_paper.py          # formulas in the LaTeX source: entries, 30 equations, pivots
python src/referee_r1_verify.py    # identity and positivity from the JSON certificate
python src/referee_r2_verify.py    # the same from the LDL^T factors, without a computer algebra system
```

The last two scripts share no code. They expand the identity in the free algebra for `n = 4, …, 7` and check it for symbolic `n`. The certificate is stored in `workspace/certificate_exact.json`, and its factorization in `workspace/ldlt_exact.json`.
