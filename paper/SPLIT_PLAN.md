# Plan for two submissions instead of one paper

Source: `paper/recht_re_unified.tex` (called U below). Theorem and section names refer to U.

**Default: submit U as it is.** It is complete and every result is stated once. Split only if a journal objects to the length or to the mixture of analysis and formalization. If you split, submit both papers on the same day and let them cite each other. Do not submit U as well.

## Paper I: mathematics

**Working title.** Failure and validity ranges in the Recht–Ré inequalities
**arXiv.** Primary `math.FA`, cross-list `math.OC`. MSC 15A45, 47A63, 46L07.

**Results, in this order**

| Result | Label in U | Proof in the paper | Lean module cited |
|---|---|---|---|
| `k = 2`: holds for `2 ≤ n ≤ 38` in all dimensions; for `d ≥ 1 + n(n-1)` it holds iff `n ≤ 38` | `thm:k2`(a),(b) | certificate for `n ≤ 38`, explicit matrices for `n ≥ 39` | `WeakVarK2Pos`, `WeakVarK2Sharp`, `WeakVarK2` |
| `λ_max(P)² ≤ ((√n + 1)/2) λ_max(T)`, constant sharp for every `n` | `lem:K` | full proof | `WeakVarK2Sharp/LemmaK.lean` (inequality only, not sharpness) |
| `1 - ρ_n` has order `n^(-3/2)` | `thm:rate` | full proof | none |
| every `k ≥ 61` and every `n ≥ k`: fails for `d ≥ n` | `thm:allk`(a),(b) | text plus finite checks | `WeakVarSmallBand`, `WeakVarAllK` |
| every `k ≥ 2`: fails for `n, d ≥ 2^(31k)` | `thm:allk`(c) | text plus finite checks | `WeakVarAllK` |
| three ranges with `k` comparable to `n`, and the exact slope `γ* = 2√2 / ln((11 + 8√2)/7) ≈ 2.43979` of De Sa's family | `thm:bands`, `prop:slope` | full proof; rows `n ≤ 220` by exact arithmetic | `WeakVarSmallBand` (ranges only, not the slope) |
| `k = 3`: holds for `3 ≤ n ≤ 77`, fails for `n ≥ 12888`, `d ≥ 8176`; examples for `k = 4, 5, 6` | `thm:k3456` | exact rational arithmetic | none; say so in the theorem |
| rational examples at `(k, n) = (7, 7), (8, 8), (8, 9)` | `thm:wv` | full proof | `WeakVar77` for `(7, 7)` |
| upper bound of the first inequality fails for `m ≥ 7`, `m ≤ n < 3/(1 - cos(2π/m))`, so the threshold exceeds `3m²/(2π²)` | `thm:upper` | full proof | `UpperBoundFactor3` |
| `m = 8`: thresholds 14 (two-sided) and 11 (upper) | `thm:m8` | counterexamples in full; validity by the certificate of Paper II | `RechtRe8` |

**Take from U.** Sections 1 (shortened), 2, 5.1, 5.2, 6.1, 7, 8, 9, 10, 12. From Section 3 only the form of a certificate (Definition `def:cert`) and Lemma `lem:sdd`.

**Write new**
1. A new introduction. Lead with the symmetrized inequality; the first inequality comes second.
2. One paragraph on what is formalized, pointing to Paper II for the method.
3. A short version of the credit table with only the rows `m = 8`, large `m` and symmetrized.

**State without softening.** Lower thresholds for `m = 6, 7`, the bound `n₀⁻(8) ≥ 14` and the lower bound for general `m` are due to Eriksson's working paper, and the matrices and the constant `2/π²` are due to Zhong. The matrices in `thm:bands` are De Sa's.

## Paper II: certificates and formalization

**Working title.** Kernel-checked sum-of-squares certificates for the Recht–Ré inequalities
**arXiv.** Primary `cs.LO`, cross-list `math.OC`. MSC 68V20, 90C22.

**Results, in this order**

| Topic | Where in U | Lean modules |
|---|---|---|
| Certificates uniform in `n`; reduction to finitely many identities in `Z[n]`; frame identities that avoid representation theory | Section 3 | `RechtReL7Core` |
| Positivity by lower triangular dyadic `T` and diagonal dominance of `TᵀCT`, checked on `Int` | Lemma `lem:sdd` | `RechtReL7Core` |
| `m = 4, …, 7`: full statements with uniform certificates | Sections 4, 5 | `RechtRe4`, `RechtRe5`, `RechtRe5Upper`, `RechtRe6`, `RechtRe7` |
| `m = 8`: index set of words without repeated letters, largest block 30 instead of 127 | Section 6.2 | `RechtReP0Core`, `RechtRe8` |
| `k = 2`, `n ≤ 38`: two integer certificates, 54 KB together, and the cut from Lemma `lem:K` | Section 9.3 | `WeakVarK2Pos`, `WeakVarK2Sharp/LemmaK.lean` |
| Counterexamples: recursion over subsets instead of enumeration; exact signs in `Z[√2]`; integer rows without rationals | Section 11.4 | `WeakVar77`, `RechtRe7`, `WeakVarK2`, `WeakVarK2Sharp`, `WeakVarSmallBand`, `WeakVarAllK` |
| General `m` upper side, no finite check | Section 7.2 | `UpperBoundFactor3` |
| What has to be trusted; kernel replay and its limits | Section 11.5 | all 13 theorems and 2 shared cores |

**Take from U.** Sections 2, 3, 4, 5.3–5.6, 6.2, 11, Appendices A and B.

**Write new**
1. A comparison with other formalizations: Zhong's repository (real matrices, operator order, `n ≥ 2⌈m/2⌉²`) and Jones's (failure at `m = n = 5`).
2. Measured build time and peak memory per development, on one stated machine. These numbers are not in U and must be measured, not estimated.
3. A short artifact guide: toolchain, `lake exe cache get`, `lake build`, how to compare `Statement.lean` with the paper.

**State without softening**
- The two-sided thresholds for `m = 4, …, 7` were announced by others first. The contribution here is the uniform method and the formalization.
- Kernel replay covers all modules of `RechtRe6`, `RechtRe7`, `UpperBoundFactor3`, `WeakVarK2`, `WeakVarK2Pos`, `WeakVarSmallBand`, `WeakVarAllK`, and 23 modules of the `m = 8` development. The other generated `m = 8` modules were checked during the build only.
- `k = 3`, the examples for `k = 4, 5, 6`, the order `n^(-3/2)`, the sharpness of Lemma `lem:K` and the slope `γ*` are not formalized.

## Where the two papers meet

| Item | Full treatment | Other paper |
|---|---|---|
| Theorem `thm:m8` | II (certificate and formalization), I (counterexamples, consequences) | each cites the other for its half |
| Theorem `thm:k2`(a) | I (statement and form of the identity) | II proves positivity of the kernels |
| Lemma `lem:K` | I | II states and uses it |
| Lemma `lem:sdd`, Definition `def:cert` | II | I states them without the proof |
| Credit table | split by rows as above | no row in both |

## Steps

1. Fill the six placeholders in the author block of U: name, affiliation, email, repository URL, commit hash, archive DOI.
2. Compile U with `latexmk -pdf paper/recht_re_unified.tex` and fix what the log reports. There is no TeX installation on the machine where U was written, so it has never been compiled.
3. Commit and tag the repository, archive the tag on Zenodo, and put the DOI and the commit hash into U.
4. Repeat the literature search for the symmetrized inequality with `k ≥ 3`. The search of December 22, 2026 did not cover it, and U makes no priority claim there. Update Section 1.6 with the result.
5. Decide: U alone, or I and II.
6. If you split: copy U twice, delete by the lists above, rewrite the two introductions, and give both papers the same repository, commit and DOI.
7. Run `python src/check_unified_paper.py` on U before copying. The program reads U only, so a split paper needs its own copy of the checks.

The older `paper/recht_re_m4.tex` treats `m = 4` alone and is contained in U. Do not submit it separately.
