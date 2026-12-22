# Step 5C - Hostile referee report, round 2 (m = 5)

**Verdict: PASS. No blocking issue. Ready for Lean 4 formalization.**

- Verifier: `src/m5_referee_r2_verify.py`, log `workspace/logs/m5_referee_r2_verify.log`: 44 checks, 0 failures, about 6 s.
- The verifier imports no project code. No `src/m5_*.py` script by the author or Referee 1 was opened, run or imported.
- The `n = 5` failure is also proved in Lean (Section 5): `workspace/scratch/m5_r2_threshold_plain.lean` compiles with axioms `propext`, `Classical.choice`, `Quot.sound` only.

**Files read beyond the prescribed list.** `AutoMath/RechtRe4/Statement.lean` (style of the frozen m = 4 statement), one search hit list in `SumIdentities.lean`, the header and the tail of `dead_ends.md`, and `dossier.md`. `CLAUDE.md` requires the dossier before any `.lean` work; it was read after the mathematical checks had passed. None of these files is used in a check.

## 1. Direct LDL^T expansion: confirmed

The sum

    sum_k w_k sum_r d_(k,r)(n) h_(k,r)^* A_k h_(k,r),   A_0 = 1 - sum A_i,   w_0 = 1, w_k = 1/n

was built from `D_full`, `L_full` and `perm` of `m5_ldlt_exact.json`. No Gram matrix is formed.

| method | range | result |
|---|---|---|
| literal expansion in the free *-algebra, `Fraction` arithmetic, quadruples enumerated | n = 6, 7, 8, both signs | equal to c - eps S_5 on every word (721, 2521, 6721 nonzero words) |
| coefficient of each word pattern of length <= 5, as an element of Q(n) | all n >= 6, both signs | 76 of 76 patterns equal, both signs |
| L D L^T = G against `m5_certificate_exact.json`, over Q(n) | 12 blocks | exact; L is unit lower triangular |

- The symbolic identity holds at every integer n >= 6. The denominators are those of D and L (no zero for real n >= 6), of 1/(N-1), 1/(N)_4 with N in {n-1, n}, and powers of n. All are nonzero there.
- Every pattern uses at most 5 letters, so it occurs for each n >= 6. The number of unnamed indices is N minus the number of named ones, which is >= 1.
- Controls: one pivot was perturbed in each of the 6 blocks, for each sign. The symbolic and literal algorithms then agree on the same wrong coefficients (6 of 6), and both detect the error (6 of 6). A perturbation of 1e-6 and a swapped sign are also detected.

## 2. Positivity of the pivots: confirmed

- 29 pivots are nonzero and 3 are identically zero.
- In s = n - 6, all 29 numerators and all 29 denominators have only nonnegative coefficients and a positive constant term. There are no exceptions, so no Sturm or SOS argument is needed.
- The integer coefficient lists stored in the JSON are the same polynomials.
- The smallest pivot value at n = 6 is 816/14929 (L:A1_std, fourth pivot).
- Control: at n = 5 both signs have negative pivots, so the certificate does not extend to n = 5.

## 3. Counterexample at n = 5: confirmed, with a small integer witness

- The A_i = v_i v_i^* from the blueprint are Hermitian with positive diagonal and determinant 0. Their sum is 46 I.
- The literal sum over 120 permutations is S_5 = [[-7615392, -311296-289376i], [-311296+289376i, -7700128]], the blueprint matrix entry for entry.
- At n = 5 the inequality reads ||S_5|| <= R with R = 120 (46/5)^5 = 24715557120/3125 = 7908978.28.

**Use w = (1, 1).** It is real and violates the bound by both tests:

| test | value | bound |
|---|---|---|
| Rayleigh quotient | w^* S_5 w = -15938112, so -w^* S_5 w / 2 = 7969056 | 7969056 * 3125 = 24903300000 > 24715557120 |
| norm | S_5 w = (-7926688-289376i, -8011424+289376i), \|S_5 w\|^2 = 127182774095872 | exceeds 2 R^2; ratio of norms 1.008274 |

**The coordinate vectors do not work.** The table gives both ratios; a value above 1 is a violation.

| w | \|w\|^2 | Rayleigh ratio | norm ratio |
|---|---|---|---|
| (1, 0) | 1 | 0.962879 | 0.964378 |
| (0, 1) | 1 | 0.973593 | 0.975075 |
| (i, 1) (Referee 1) | 2 | 1.004825 | 1.005609 |
| **(1, 1)** | 2 | **1.007596** | **1.008274** |
| (1, 1-i) | 3 | 1.020654 | - |
| (2-i, 1-2i) | 10 | 1.021677 | - |
| (2+2i, 3) | 17 | 1.022162 | - |

The supremum is 1.022242 (blueprint value).

**Real matrices.** Replacing each A_i by [[Re, -Im], [Im, Re]] gives five real symmetric PSD 4x4 matrices with sum 46 I_4, and w = (1, 1, 0, 0) violates the bound with the same numbers. So the real version of the inequality also fails at n = 5.

## 4. Alignment with the literature

**arXiv:1202.4184.** `bias-conj` compares ||E_wo[A_(i1)...A_(ik)]|| with ||E_wr[...]||. E_wo is (n-k)!/n! times the sum over distinct tuples, and the source notes E_wr = ((1/n) sum A_i)^k. At k = 5 this is exactly the inequality audited here. The conjecture's second inequality, `weak-variance-conj`, is not covered.

**arXiv:2610.04874.** The statement is -I <= W_(m,n) <= I for PSD matrices with sum A_i <= n I. By scaling, and because S_5 is self-adjoint, it is equivalent to the norm inequality. At m = 5 the stated ranges are:

| result there | range at m = 5 |
|---|---|
| Theorem `both`, n >= 2 ceil(m/2)^2 | n >= 18, both bounds |
| Theorem `m3`, n sin^2(pi/(2m)) >= ceil(m/2) - 1 | n >= 21, both bounds |
| Theorem `low`, n >= 4 m^2 | n >= 100, lower bound with a gap |

- So n = 6..17 is outside the stated theorems, as the blueprint says.
- The blueprint's caveat is also right. His sufficient condition `tar`, recomputed in floating point, fails for n = 6..10 and holds for n = 11..30. Only n = 6..10 is out of reach of his method as written.
- **The failure at (m, n) = (5, 5) is not new.** The introduction of arXiv:2610.04874 credits it to Lai and Lim (2020). An article may present the explicit integer tuple, but not the failure itself, as a contribution.
- No literature search was done in this round, so no priority claim is supported by this report.

## 5. Lean 4 architecture

**Recommended `TargetProp`: the conjunction.** It implies the `iff` form, and it is stronger because it fixes d = 2 for the failure.

    def TargetProp : Prop :=
      (∀ n d : ℕ, 6 ≤ n → 1 ≤ d → ∀ A : Fin n → Matrix (Fin d) (Fin d) ℂ,
          (∀ i, (A i).PosSemidef) → lhs A ≤ rhs A) ∧
      ∃ A : Fin 5 → Matrix (Fin 2) (Fin 2) ℂ, (∀ i, (A i).PosSemidef) ∧ rhs A < lhs A

- `lhs A` is ‖(n(n-1)(n-2)(n-3)(n-4))⁻¹ • distinctSum A‖ with real casts, and `rhs A` is ‖((n:ℝ)⁻¹ • ∑ i, A i) ^ 5‖. The norm is `Matrix.Norms.L2Operator`, as for m = 4.
- The `iff` form is correct only with d quantified inside the left side: `∀ n ≥ 5, (∀ d ≥ 1, ∀ A PSD, ineq) ↔ 6 ≤ n`. For fixed d = 1 the inequality holds at n = 5.
- Keep it as the corollary `threshold_iff`. It is proved from `TargetProp` in the scratch file.

**The second conjunct is already proved.** `workspace/scratch/m5_r2_threshold_module.lean` (in the project's `module` format) and `m5_r2_threshold_plain.lean` (same proofs, prints axioms) both compile with exit code 0 and no warnings, in about 16 s each. Theorem: `fails_at_five`.

- The proof is about 70 lines, not 15. The norm step is short with w = (1, 1): `Matrix.l2_opNorm_mulVec`, then `norm_num` and `nlinarith`. No eigenvalue or square root appears.
- The work is in evaluating the 120-term sum. `decide +kernel` gets stuck on `∑ f : Fin 5 ↪ Fin 5`, because that `Fintype` instance does not reduce in the kernel. Reindexing to `Equiv.Perm (Fin 5)` over `GaussianInt` fixes this.
- `decide +kernel` is not `native_decide` and adds no axiom.
- When freezing the statement, trim the imports and write `lhs` and `rhs` out in full if a definition-free statement is preferred.

**The first conjunct is not formalized.** It is the remaining work, along the lines of Section 5 of the round 1 report.

## Minor notes

1. "Fails at n = 5" means "fails for some d". The witness has d = 2, and zero padding gives every d >= 2.
2. `m5_ldlt_exact.json` is the version rewritten by Referee 1, not the author's file. This does not weaken the result: L D L^T = G was rechecked against the author's Gram matrices.
3. The vector (0, 1) suggested in the task does not work, and neither does (1, 0).
4. Not audited: the SDP and GPU table (blueprint Section 3), including sup R_+ = 1 at n = 5. The proof does not use it.
5. 60 random complex tuples at n = 6 gave a largest ratio of 0.5716. This tests the formulas only; random tuples stay far from the extremum.
