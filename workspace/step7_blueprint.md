# Step 7 blueprint: m = 6 threshold, and weak variance at k = 2

## 0. Results

| # | statement | status |
|---|---|---|
| A | m = 6 norm inequality holds in every dimension **iff n >= 8**, so n_0(6) = 8 | exact, one certificate per sign for all n; independently verified; not refereed |
| B | W_6 <= I for all n >= 7 (upper side) | exact, same status. Already claimed publicly by Eriksson |
| C | k = 2 second inequality for **3 <= n <= 28**, every dimension | exact, one certificate per n; independently verified; not refereed |
| D | second inequality fails at (7,7), (8,8), (8,9) with **rational** n x n matrices | exact |
| E | k = 2 for all n >= 3 | **not proved.** Level 3 stops at n = 28 |

Not done: hostile referee rounds, Lean, literature search (WebSearch denied). Make no priority claim before a search.

## 1. m = 6

W = (1/(n)_6) sum over distinct 6-tuples of A_i1...A_i6, with A_i >= 0 and sum A_i <= nI. Below, A_i is rescaled so that sum A_i <= I, and A_0 = I - sum A_i. Then W = n^6/(n)_6 S_6.

### 1.1 Failure at n = 6, 7 (exact)
A_j = I + q(1 f_j^T + f_j 1^T), f_j = e_j - 1/n: n x n, PSD iff (n-1)q^2 <= 1, sum A_j = nI, and W1 is a multiple of 1.

| n | q | 1^T W 1 / n | De Sa value (q^2 = 1/(n-1)) |
|---|---|---|---|
| 6 | 4/9 | -736255/531441 = -1.3854 | -176/125 |
| 7 | 2/5 | -15939/15625 = -1.0201 | -235/216 |
| 7 | 11/27 | -418817152/387420489 = -1.0810 | |

### 1.2 SDP landscape (floating point, about 4 digits)
**L6 is unbounded** for both signs and every n. In degree 6 only squares h*h with deg h = 3 contribute; the Gram diagonal of the cubic words must be 0 while an off-diagonal entry is +-n^6/(n)_6. L7 is the first usable level.

| n | sup(-W), L7 | sup(+W), L7 |
|---|---|---|
| 6 | 1.4089 | 1.354 |
| 7 | 1.147 | 1.000 |
| **8** | **0.9926** | 1.000 |
| 9 | 0.8911 | 1.000 |
| 10 | 0.8197 | 1.000 |
| 11 | 0.7669 | 1.000 |
| 12 | 0.7263 | 1.000 |
| 13 | 0.6941 | 1.000 |
| 14 | 0.6680 | 1.000 |
| 15 | 0.6465 | 1.000 |
| 16 | 0.6284 | 1.000 |
| 17 | 0.6129 | 1.000 |
| 18 | 0.5996 | 1.000 |
| 25 | 0.5413 | 1.000 |
| 100 | 0.4482 | 1.000 |

Best explicit circulant tuple at (6,8): 0.9547 (d = 8, rank 4). At (6,7): 1.1304.

### 1.3 The uniform certificate
Take S_n-invariant symmetric kernels K_0(u,v) (multiplier A_0) and K_1(u,v) (multiplier A_k, with k marked), for words u, v of length <= 3:

    1 +- W = sum_uv K_0(u,v) u^* A_0 v + sum_k sum_uv K_1(u,v) u^* A_k v

1. **Identity.** Comparing the coefficient of each word gives 636 equations with constant coefficients. Each K_1 entry occurs in exactly one of them. So 372 entries are free, and the others follow without division by polynomials in n.
2. **Ansatz.** Every free entry is a + b/n (multiples of 2^-10 for L, 2^-12 for U). All entries have denominator prod_{j<=5}(1 - j/n).
3. **Positivity.** K_X >= 0 iff the matrices <F_p|K_X|F_q> are PSD for each irrep. The F_p span everything when N >= 6, so for n >= 7. After scaling rows by powers of n, entries are polynomials in x = 1/n of degree <= 12.
4. **PSD for all n.** With x = (lo + hi t)/(1+t), every coefficient matrix in t has positive exact pivots.
5. **Upper side.** A_i = I/n forces the kernel vector y_w = n^-|w| in the trivial A_k block. It is imposed exactly, and that index is removed.

Block sizes: A_0: 9, 14, 7, 7, 1, 2, 1. A_k: 23 (22 for U), 28, 10, 10, 1, 2, 1. One x-interval per block, except the trivial A_k block for U, which needs a subdivision. Zhong's theorem is not used.

### 1.4 Checks
| check | result |
|---|---|
| orbit engine against brute-force expansion, random invariant functional | exact, 0 bad entries |
| scalar point, De Sa moments, random tuples, unreduced matrices, m = 4 and 5 values | pass |
| uniform: 1156 word patterns per side, rational functions of n | 0 wrong |
| uniform: 28 blocks, own word counting and interpolation, exact pivots | all PD |
| uniform: complete kernels on all words (L n = 8, 9, 11; U n = 7, 8, 9) | PSD numerically, U with the one expected zero |
| finite certificates L n = 8..20, 25 and U n = 7..20, 25 | 29 of 29 verified |
| tampered or false inputs (entry + 1e-9; L claimed from n = 7) | all rejected |

## 2. Weak variance, k = 2

T = sum A_b A_a^2 A_b, Q = sum A_a^4. Claim: lam_max(T - Q) <= (1 - 1/n) lam_max(T).

- Certificates: n(n-1) - (T - Q) as SOS in the scaling T <= n^2, with multipliers 1 (degree 3), A_a (degree 2), n^2 - T (degree 1). Verified for every n = 3..28.
- **Level 3 is not tight from n = 29 on.** Excess over 1 - 1/n: 4.6e-6 (n = 29), 1.7e-5 (30), 3.5e-4 (40), 1.0e-3 (60), 1.5e-3 (100). Adding I - A_a >= 0 or I - A_a^2 >= 0 does not help.
- Level 4 is tight at n = 30 (floating point, no certificate) and loose at n = 60 (5.6e-4) and n = 100 (1.3e-3).
- No violation found at large n: generic GPU search at n = 30, 60, 100 and S_n-equivariant tuples up to n = 1000. So the gap looks like slack in the relaxation, but this is evidence, not proof.

### Rational counterexamples for larger k
B_j = I + (g-1)(J/n + n/(n-1) f_j f_j^T) + q(1 f_j^T + f_j 1^T), PSD iff g >= 0 and g^2 >= (n-1)q^2. Test vector: all ones.

| (k,n) | g, q | common denominator | ratio, rational | ratio, Q(sqrt 2) |
|---|---|---|---|---|
| (7,7) | 7/10, 2/7 | 980 | 1.008370 | 1.022419 |
| (8,9) | 17/24, 1/4 | 576 | 1.003182 | 1.006246 |
| (8,8) | 5/7, 4/15 | 735 | 1.085653 | 1.105367 |

Exact Q(sqrt 2) values: (7,7) 10361956307/11609505792 + 1066188193/11609505792 sqrt 2; (8,9) 31979664678265/35184372088832 + 2421469045629/35184372088832 sqrt 2.

## 3. Next steps
1. Two hostile referee rounds on A, using `m6_uniform_cert_{L,U}.json`.
2. Lean, quick target: D at (7,7) over Q.
3. Lean, main target: A. The data is much larger than for m = 5 (1008 kernel entries, blocks up to 28 x 28), so reduce the word basis first.
4. k = 2, n >= 29: higher levels will probably not give all n. Look for an analytic argument.
5. Literature search on the m = 6 lower side before any claim.

## 4. Files
| file (workspace/) | content |
|---|---|
| m6_uniform_cert_L.json, m6_uniform_cert_U.json | uniform certificates |
| m6_uniform_fit_L.pkl, m6_uniform_fit_U.pkl | generator inputs |
| m6_cert_{L,U}_n*.json, wv_k2_cert_n*.json | finite certificates |
| m6_witness_n6_rational.json, m6_witness_n7_rational.json, wv_witness_*_rational.json | counterexamples |

Verify (each takes seconds):

    python src/m6_verify_uniform.py workspace/m6_uniform_cert_L.json words
    python src/m6_verify_uniform.py workspace/m6_uniform_cert_L.json psd Ak_1
    python src/m6_verify_cert.py workspace/m6_cert_L_n8.json
    python src/wv_verify_cert.py workspace/wv_k2_cert_n28.json

Regenerate: `m6_uniform.py L 8 1 12 FIT`, then `m6_uniform_exact.py FIT 10 6 OUT` (U: `7 1 12`, 12 bits); `wv_k2_cert.py n 60`, and `wv_k2_cert_n6.py 0.25 0.1` for n = 6.
