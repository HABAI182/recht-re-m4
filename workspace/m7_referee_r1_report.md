# Referee round 1: m = 7 thresholds and the 2/π² lower-bound theorem

**Verdict: CONDITIONAL.** I could not break any mathematical claim in scope. The condition is attribution: the "brand-new" family and its constants 2/π² and 1/(2π²) are already in Zhong, arXiv:2610.04874, section 1.1.

| audit | mathematics | novelty |
|---|---|---|
| 1. Uniform certificates (L, n ≥ 11; U, n ≥ 9) | PASS | not checked |
| 2. Counterexamples at n = 7, 8, 9, 10 (lower) and n = 7, 8 (upper) | PASS | not checked |
| 3. Asymptotic theorem and five witnesses | PASS | **FAIL** |

So for m = 7 and n ≥ 7, the lower side holds iff n ≥ 11 and the upper side holds iff n ≥ 9.

Verifier: `src/m7_referee_r1_verify.py`, 73 of 73 checks pass, exit code 0, about 30 s. It imports only the standard library, numpy and sympy. Full data: `m7_referee_r1_verdict.json`.

## 1. Certificates (Audit 1)

| check | L | U |
|---|---|---|
| 1156 word patterns, exact in n | 0 nonzero | 0 nonzero |
| random complex PSD tuples, d = 2, 3, A_0 = 0 and A_0 > 0 | n = 11, 12: error ≤ 2.1e-13 | n = 9, 10: error ≤ 1.7e-13 |
| 14 isotypic blocks, exact LDLᵀ | one interval [0, 1/11] each | [0, 1/9], no gaps; Ak_0 in 5 pieces, Ak_2 in 2 |
| full kernels, exact rank | n = 11: 1464 and 1464 of 1464 | n = 9: 820 and 819 of 820 |
| control one step below | not PSD at n = 10 | not PSD at n = 8 |

- For U:Ak_0 the vector y_w = n^(-|w|) is in the kernel identically in n. Its entry at the empty word is 1, so that index can be removed.
- The blocks were rebuilt from polytabloids. Multiplicity times dimension adds up to the number of words, and the basis is independent for every n in range, so no block is missing.
- As a second argument, both kernels were restricted to the vectors fixed by S_(N-3) (sizes 99 and 173). These are exactly PSD at n = 11 and n = 9.

## 2. Counterexamples (Audit 2)

All values are exact, every matrix is PSD, and every 7-tuple was summed.

| (7, n) | side | value |
|---|---|---|
| 7, 8, 9 | lower (De Sa) | -337/216, -64/49, -559/512 |
| 10 | lower, step-10 file | ratio 1383778589539536/1347646586640625 = 1.026811 |
| 10 | lower, β = 1/16, κ² = 1/6 | -1859375/1769472 = -1.050808 |
| 7 | upper, file | ratio ≥ 1.556894 |
| 8 | upper, file | ratio ≥ 1.039877 |

The matrices in the step-10 file at n = 10 do not sum to 10 I. The sum is (725/72) I - (1/144) J, and the ratio correctly uses λ_max = 145/144.

**Simpler witnesses found here, useful for Lean:**
- (7,10) lower: β = 11/200, κ = 2/5. All entries are rational, the sum is exactly 10 I, and the value is -65667056049/62500000000 = -1.050673.
- (7,8) lower: β = 1/8, κ = 1/2, value -4187/4096.
- (7,7) upper: the 3 × 3 spin-1 octahedron plus A_7 = I, W = (81/80) I. The Fano frame, also 3 × 3, gives W = (437/360) I.

## 3. Asymptotic theorem (Audit 3)

**The theorem is correct.** I checked these steps:
- The recurrence, symbolically and against all tuples at (5,5), (6,7), (6,8) and (7,10).
- PSD and ΣA_j = nI. These hold on the larger range -1/(n-2) ≤ β ≤ 1.
- The closed form, the monotonicity of φ, and ρ > 1 for β < 1/n.
- The corollary for m = 5..30 (lower) and m = 20..40 (upper). For every covered (m, n) there is also an explicit rational β with |c_m| > 1.
- The threshold table: 6, 8, 11, 14, 18, 22 for the family (exact root counts, up to 7 values of n past each threshold), 83 and 510 by a float scan, and the De Sa column.

| witness | value |
|---|---|
| (6,8) | -294151/296352 (no violation, as claimed) |
| (7,10) | -1859375/1769472 |
| (8,13) | -7518028007/7256313856 |
| (9,17) | Y_9/320⁹ with Y_9 = -35345020219568842342400, about -1.004566 |
| (10,21) | -19103419735776/19073486328125 |

**Gap in the sketch, closed here.** At m = 5 and m = 20 the bound from sin x < x gives 4.5036 and 19.7513, which is below m. The diagonal case then needs m s_m > jπ checked directly. It holds:
- At m = 5, (4+3i)⁵ = -3116-237i.
- At m = 20, an exact integer power shows two half turns.
- For the other m, m s_m > √(2m-1), which exceeds π for m ≥ 6 and 2π for m ≥ 21.

**A sharper and shorter form.** Since n² - (2n-1) = (n-1)², we have s_n = arccos(1 - 1/n). So m s_n > jπ is the same as n < 1/(1 - cos(jπ/m)). This gives

n_0⁻(m) > 2m²/π² for m ≥ 5, and n_0⁺(m) > m²/(2π²) for m ≥ 20,

without the "-1".

**The upper diagonal claim is weak.** Appending A = I to an (m,m) tuple leaves W unchanged at (m+1,m+1). Starting from 81/80 at (6,6), the upper side fails at n = m for every m ≥ 6, not only m ≥ 20.

## 4. Why the verdict is conditional

- **D1, attribution.** Zhong's matrices in eq. (ai) are the same family, with α = 1-β and β_Z² = κ²(n-1). His choice (m-1)θ = ℓπ gives failure for n < 1/(1 - cos(ℓπ/(m-1))), and the paper states C* ≥ 2/π². What is left as an improvement is m in place of m-1. At m = 7 the bound moves from 7.46 to 10.10, but the leading constant does not change.
- **D2, conjectures.** "lim n_0⁻(m)/m² = 2/π²" and "the family thresholds are exact" are open. The second is verified only for m = 5, 6, 7. Zhong guesses 4/π² for the constant covering both sides, so the two expectations may conflict.

To reach PASS: cite Zhong for the family and the constants, drop the novelty wording, and mark both conjectures as open.

Minor points:
- The certificate files store the number of subintervals but not the endpoints.
- The (6,8) match with the SDP value is numerical and does not prove optimality.

## 5. Lean 4 notes for m = 7

- **Drop the cubic block.** For |u| = |v| = 3, K_1(u,v) = K_0(u,v), except at the all-distinct pattern, where it differs by ±n⁷/(n)_7. This removes 468 of the 1008 entries.
- **L is simple.** All but one entry is of the form a + b/n. With s = n - 11, after cancelling common factors 1 - j/n, every block has positive definite coefficient matrices. Only Ak_11 needs a multiplier, n. Degrees are 1 to 7.
- **U is heavier.** Only one entry (all orders counted) is of the form a + b/n. With s = n - 9, 13 blocks need a single expansion, with these multipliers:

| U block | multiplier |
|---|---|
| A0_3 | n² |
| Ak_1 | n² |
| Ak_2 | n⁴ |
| other blocks except Ak_0 | none |
| Ak_0 (22 × 22) | exact points n = 9..31, then s = n - 32 with n⁶ |

- **Counterexamples.** For the lower side use β = 1/n, κ² = 2/n, where c_{k+2} = (2 - 2/n)c_{k+1} - c_k, or the rational matrices in section 2. For the upper side at n = 7 use the octahedron plus I. At n = 8 the only audited witness is the 9 × 9 file.

## 6. Not audited

- The L7 SDP table, which is floating point.
- The seeds U1 complement, U2 and L1.
- The Lean proof of WeakVar77.
- The literature. WebSearch was denied, and I read only the local copy of Zhong's paper, so no m = 7 priority claim is supported yet.

My first run had 2 failures out of 72 checks. Both were errors in my own tests, not in the claims; the verdict file describes them.
