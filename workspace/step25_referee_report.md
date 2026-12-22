# Step 25: referee report on step 24, and witnesses for n = 50, 51

**Verdict: PASS. No mathematical flaw found.** Nothing here is in Lean. `dossier.md` does not exist in this workspace, so the pre-triage step had nothing to read.

## 1. The certificate for n = 38 (PASS)
`src/s25_k2_cert38_referee.py`, exit 0, 17 s, 32-thread machine. No project imports; numpy only in the dense test. The step 24 verifier `s24_k2_verify38.py` was not opened. The generator `s24_k2_round38.py` was read for the file format, so the format convention is not independent; the dense test below is what checks it.

| Check | Result |
|---|---|
| Direction of Lemma K | `(2c^2-1)^2 >= 38` and `2c^2-1 > 0`, exact, so `c >= sqrt((sqrt 38+1)/2)` (excess 8.8e-9). `T <= n^2` then gives `lam_max(P)^2 <= ((sqrt n+1)/2) n^2 <= (cn)^2`. c - 1e-7 is rejected |
| Identity | 5296 patterns of length <= 8, all residuals exactly 0; class sizes sum to 38^L for L = 0..8 |
| Kernel tables | every joint pattern present once, no conflicting entries |
| Positivity | 16 levels (S0: 5, A_k: 4, T: 3, P: 4), exact elimination, all pivots >= 0. One zero pivot with a zero row in each of S0, A_k, P (level 0, the scalar point); none in T |
| Full space | dimensions sum to n^L at every length; the exact Gram matrix of every level is positive definite |
| Dense matrices | 6 tuples, d = 2, 3, 4 (generic, rank one, near the identity): norm of LHS - RHS at most 1.6e-12; the four Gram terms are PSD, smallest eigenvalue 0.447 |
| Controls | n = 39 (279 residuals, and c is too small), one sign flip, one entry + 1e-15: all rejected. A flipped diagonal entry is also rejected by the PSD test alone |

Methods differ from the generator's. The identity is expanded forward from the kernel entries. Positivity uses functions on injections with vanishing marginals (level r) and the regular representation of S_r; the proof is in the file header. The dense test sums over concrete words by tensors and never uses word coefficients.

`src/s25_k2_level_selftest.py` (exit 0) compares this reduction with full spectra of random invariant kernels at N = 6: agreement to 1.2e-11. Its first run failed because one control was badly designed: with a single three-letter type the wrong convention for S_3 cannot be seen. With three such types the wrong convention is detected (error 88).

**Lemma K.** I read the proof in `step16_report.md` 2.3 and re-derived steps 2 to 5 by hand (the b = a term, the two Cauchy-Schwarz steps, the minimum `2z^{3/2}/(1+sqrt z)`, convexity). They are correct. It remains a hand proof, and n = 29..38 depends on it.

The identity is formal, so the result covers complex Hermitian as well as real symmetric tuples.

## 2. The family for 39 <= n <= 9834496 (PASS)
- **Criterion, read by hand.** Correct: `lam - T > 0` on (n), (n-1,1), (n-2,2), (n-2,1,1), whose dimensions with multiplicity sum to 1+n(n-1), and a negative determinant of `lam0 - W` on the trivial part. The powers of V and n used to clear denominators are right.
- **Step 24 program** rerun: exit 0, 16 s.
- **`src/s25_k2_family_audit.py`**, exit 0, 41 s:
  - The reduced forms of T and Q equal full-vector integer evaluation at n = 39, 45, 50, 51 on all four types (exact; test data near the family, rational).
  - At the same n, all nine polynomials equal direct evaluation in Z[t]/(t^4-n) (exact), and all nine are positive at t = n^(1/4) (3000 digits).
  - A separately written Descartes test, `t = (a+bx)/(1+x)`, gives nonnegative coefficients for all nine on [2.498, 56] without subdivision.
- `t = n^(1/4)` is irrational at these n, so the match with integer matrices is made in two exact steps, not one.
- **Limits.** The audit imports the step 24 polynomial builder; the identities above are what test it. The reduced forms were compared with full vectors only at the four n listed.
- **Cosmetic:** a docstring in `s24_k2_uniform_pairs.py` says "seven integer polynomials"; there are nine.

## 3. Witnesses for n = 50, 51
Files `workspace/s25_k2_witness_n50.json` and `_n51.json`, same schema as n = 39..49. They were found by numerical search started from the n = 49 witness, then rounded; they are not roundings of the family formula. Generator: `src/s25_k2_round_50_51.py`.

`src/s25_k2_verify_50_51.py`, exit 0, 62 s, treats all 13 values n = 39..51 alike:
- **Exact:** `check` of `s24_k2_pair_referee.py` passes for all 13.
- **Numerical, written separately:** dense d x d matrices (d up to 2551) from the definition give `lam_max(T) < mu` and a positive excess for all 13.
- mu changed by -0.1 or +0.1 percent is rejected.

| n | d | exact excess (relative to mu) | dense excess (relative to lam_max T) |
|---|---|---|---|
| 39 (smallest) | 1483 | 1.2966e-7 | 1.2966e-7 |
| 50 | 2451 | 1.3750e-5 | 1.4025e-5 |
| 51 | 2551 | 2.1360e-5 | 2.1787e-5 |

The `excess` field in the two new files is the floating value relative to lam_max(T); a proof should use only g, w, mu, psi.

## 4. Status of the classification
"The k = 2 inequality holds iff n <= 38" now has a separate-session referee for its two new parts, n = 38 and the family. Not rechecked today: n = 2..37 (earlier steps) and n >= 52 (Lean).

Logs: `workspace/s25_k2_*.log`. No Lean file was touched; nothing was committed.
