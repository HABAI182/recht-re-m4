# Referee round 2: m = 7 thresholds and the frame bridge

**Verdict: PASS. `RechtRe7/Statement.lean`: GO** (conditions in section 5).

For n ≥ 7 and every d: the lower side holds iff n ≥ 11, the upper side iff n ≥ 9, and the norm inequality iff n ≥ 11.

| check | result |
|---|---|
| 1. Certificates L (n ≥ 11) and U (n ≥ 9) | PASS |
| 2. Counterexamples at n = 7, 8, 9, 10 (lower) and n = 7, 8 (upper) | PASS |
| 3. Frame matrices N_λ (Channel 14, risk 1) | PASS, Option A works |

Verifier: `src/m7_referee_r2_verify.py`, 320 of 320 checks pass, exit code 0, about 7 s. It uses the standard library and numpy only. Full data: `m7_referee_r2_verdict.json`.

Before writing it I printed the first 60 lines of `src/m7_verify_uniform.py` to learn what the certificate format means. I took no code from it.

## 1. Certificates

**Identity.** Every kernel entry was expanded in the free algebra and sent to the word patterns it produces. All 1156 patterns cancel exactly in n, for L and U. A wrong sign and three changed entries are rejected.

**Blocks.** Each block is a trace of the kernel against the Young projector e_λ = (dim/N!) Σ χ_λ(g) g, computed symbolically in N.
- The characters agree with the Murnaghan–Nakayama rule on every class of S_8, S_9, S_10.
- Their coset averages agree with direct enumeration, and the projector matrices are idempotent and orthogonal.
- Multiplicity times dimension adds up to the number of words, so no block is missing.
- At n = 11 (L) and n = 9 (U) the eigenvalues of the full kernels (1464 and 820 words) equal those of the blocks with the right multiplicities.

**Positivity.** Every coefficient matrix is positive definite by exact LDLᵀ, and also by an exact integer lower-triangular T with TᵗCT strictly diagonally dominant.

| case | expansion | multiplier |
|---|---|---|
| L, all 14 blocks | s = n - 11 | none |
| U, 11 blocks | s = n - 9 | none |
| U:Ak_2 and U:A0_3 | s = n - 9 | n² |
| U:Ak_0 | n = 9..31 one by one, then s = n - 32 | none |

These multipliers are for features taken as averages over their free letters. Round 1 used another basis, so its multipliers differ.

**Other tests.**
- The vector n^(-|w|) is in the kernel of U:Ak_0 identically in n.
- Random complex PSD tuples, d = 2 and 3: the largest error is 1.8e-13 (U at n = 9..12, L at n = 11, 12). L was not tested at n = 9, 10, where it does not hold.
- L is not PSD at n = 10, and U is not PSD at n = 8.

## 2. Counterexamples

All values are exact, and every matrix is PSD.

| (7, n) | side | witness | value |
|---|---|---|---|
| 7, 8, 9 | lower | De Sa, over Q(√(n-1)) | -337/216, -64/49, -559/512 |
| 7 | lower | β = 0, κ = 2/5, scale 35 | -23323/15625 = -1.4927 |
| 8 | lower | β = 0, κ = 4/11, scale 11 | -2092327/1771561 = -1.1811 |
| 9 | lower | β = 1/25, κ = 2/5, scale 25 | -283320747/244140625 = -1.1605 |
| 10 | lower | β = 11/200, κ = 2/5, scale 1000 | -65667056049/62500000000 = -1.0507 |
| 10 | lower | β = 2/35, κ = 2/5, scale 175 | -271956717/262609375 = -1.0356 |
| 10 | lower | step-10 file | ratio 1383778589539536/1347646586640625 = 1.0268 |
| 7 | upper | octahedron and I, 3 × 3 | W = (81/80) I |
| 7 | upper | Fano frame, 3 × 3 | W = (437/360) I |
| 7 | upper | file, 8 × 8 | ratio ≥ 1.556998 |
| 8 | upper | file, 9 × 9 | ratio ≥ 1.039877 |

- The rational lower witnesses are A_j = I - βP + βn z_j z_jᵀ + κ(1 z_jᵀ + z_j 1ᵀ), with z_j = e_j - 1/n. "Scale" is the factor that makes them integer matrices. They sum to nI, and no square roots are needed.
- For the step-10 file, λ_max(ΣA_j/10) = 145/144 exactly. For the two upper files, λ_max was enclosed on the whole space by exact LDLᵀ.
- **Octahedron:** the matrices are A = (3/2)(J_k² ± J_k) and A_7 = I. I first tried I ± J_k, which has the same sum but gives W = -(17/45) I. Write the matrices out in any text or Lean file.
- **Fano:** the entries are powers of exp(2πi/7), so this frame is not rational. In Lean, use the octahedron, where 2A has Gaussian-integer entries.

## 3. Frame bridge

**The inertia is the same.** Let G be the Gram matrix of the features. Then N = G⁻¹ M G⁻¹ / e_λ with G positive definite and e_λ > 0, so N and M have equal inertia by Sylvester's law. I also checked this by exact elimination at several n, including one step below the threshold, where both are indefinite in the same way.

**Equation (★) holds exactly in Q(n)** on all 381 + 1519 ordered orbits, for the m = 7 certificates and also for both m = 6 certificates. All factors of D(n) and e_λ(n) are of the form n - j with j ≤ 6; the exponents are in the verdict file.

**Option A works directly on N:**

| N block | expansion | multiplier |
|---|---|---|
| L, all 14 | s = n - 11 | none |
| U, 11 blocks | s = n - 9 | none |
| U:Ak_2 | s = n - 9 | n |
| U:A0_3 | s = n - 9 | n² |
| U:Ak_0 (22 × 22) | n = 9 alone, then s = n - 10 | none |

- **Simpler than planned:** U:Ak_0 does not need the 23 separate points n = 9..31. A single expansion in s = n - 9 with multiplier n¹⁰ also works.
- **Simpler still for the two-sided theorem:** U is then needed only from n = 11. Every U block has one expansion in s = n - 11, and only A0_3 needs a multiplier, n. The 9 × 9 witness at n = 8 is not needed either.

## 4. Lean trial

I ran Channel 14's `checkSDD` with `decide +kernel` on all 28 frame blocks for m = 7 (161 coefficient matrices, and U:Ak_0 at n = 9). All are accepted, two altered matrices are rejected, and the reported axioms are the three standard ones.

- **Cost:** about 7 s per 28 × 28 matrix and 3 s per 22 × 22, about 4 minutes of kernel time in total. Channel 14 estimated 0.05–0.3 s per block, which is too low.
- **Size:** T needs at most 5 digits. C has up to 25 digits and TᵗCT up to 28.
- Only C and T need to be stored; the kernel can compute the products.

This covers positivity only. The identity, equation (★) and the operator lemma are not yet in Lean.

## 5. Conditions for the statement

- Positive clause: n ≥ 11, d ≥ 1.
- Negative clause: n = 7 for d ≥ 3, n = 8 for d ≥ 8, n = 9 for d ≥ 9, n = 10 for d ≥ 10. Smaller d is not covered by the witnesses audited here.
- Assume n ≥ 7 in any "iff". For n < 7 the sum is empty.
- Use complex matrices and a real normalising factor, as in `RechtRe5`.

`RechtReL7Core`: GO as well.

## 6. Credit and limits

- The one-parameter family and the constants 2/π² and 1/(2π²) are due to Zhong, arXiv:2610.04874, section 1.1. This settles the condition of round 1.
- Not audited: priority of the m = 7 thresholds, the floating-point SDP table, and the project's Lean files. Do a literature search before any priority claim.
- My first run had 59 failures, all from errors in my own script. The verdict file lists them.
