# Duet Channel 11 (`m6-lean4-and-m7-phase`) — Full Report
URL: `https://claude.ai/duet/chan_01CTvSuEvXtkwW6R3zL99xJb`
Completed: `2026-12-22T05:19Z`

## 0. Findings at a glance
1. **De Sa family in one-line closed form `[proved]`**: $A_j = I + \kappa(\mathbf{1} z_j^T + z_j \mathbf{1}^T)$ with $z_j = e_j - \mathbf{1}/n$ and $0 < \kappa^2 \le 1/(n-1)$. Then $\sum A_j = n I$ and EVERY injective product sends $\mathbf{1}$ to $a_m \mathbf{1} + (\perp \mathbf{1})$ with
   $$a_m = \mathrm{Re}(1 + i\kappa)^m = \sum_k \binom{m}{2k} (-\kappa^2)^k, \quad W \mathbf{1} = a_m \mathbf{1}.$$
   De Sa's choice is $\kappa^2 = 1/(n-1)$.
2. **`(6,6)` lower side — exact $2 \times 2$ Gaussian-integer witness `[proved]`**: 6 Bloch octahedron states ($\pm x, \pm y, \pm z$), $A_j = 2 P_j$, $\sum A_j = 6 I_2$, $\sum_{\sigma \in S_6} A_{\sigma(1)}\cdots A_{\sigma(6)} = -768 I_2 \implies W_{6,6} = -\frac{16}{15} I_2$!
3. **`(6,6)` upper side — exact $3 \times 3$ Gaussian-integer witness `[proved]`**: spin-1 octahedral coherent states $B_j = 2 P_j$ ($v = (0,1,\pm i), (\pm i,0,1), (1,\pm i,0)$), $A_j = \frac32 B_j$, $\sum A_j = 6 I_3$, $\sum_\sigma \prod B = 64 I_3 \implies W_{6,6} = +\frac{81}{80} I_3$! (Independently derives Eriksson's `81/80`!)
4. **`(6,7)` lower side — exact RATIONAL $7 \times 7$ integer-scaled witness `[exact]`**: De Sa recursion with rational $\kappa = 2/5$ ($\kappa^2 = 4/25 \le 1/6$):
   $$a_6 = -\frac{15939}{15625} \approx -1.02010 < -1, \quad 35 A_j = 35 I + 14(\mathbf{1} e_j^T + e_j \mathbf{1}^T) - 4 J, \quad w = \mathbf{1}.$$
   NO $\sqrt{6}$ needed! (Exact $\kappa^2 = 1/6$ gives $-235/216$.)
   And `(6,6)` rational De Sa with $\kappa = 4/9$ gives $a_6 = -736255/531441 \approx -1.3854$ ($27 A_j = 27 I + 12(\mathbf{1}e_j^T + e_j\mathbf{1}^T) - 4J$).
5. **Exact De Sa phase diagram for $m = 5, 6, 7, 8$ `[exact]`**:
   - $m = 5$: fails $n = 5$ ($n_0(5) = 6$)
   - $m = 6$: fails $n = 6$ ($-176/125$), $n = 7$ ($-235/216$); holds at $n = 8$ ($-288/343$) $\implies n_0(6) \ge 8$
   - $m = 7$: fails $n = 7$ ($-337/216$), $n = 8$ ($-64/49$), $n = 9$ ($-559/512$); holds $n = 10$ ($-664/729$), $n = 11$ ($-757/1000$) $\implies n_0(7) \ge 10$
   - $m = 8$: fails $n = 8$ ($-3968/2401$), $n = 9$ ($-5983/4096$), $n = 10$ ($-8432/6561$), $n = 11$ ($-11279/10000$); holds $n = 12$ ($-14464/14641 \approx -0.98791$), $n = 13$ ($-17903/20736$) $\implies n_0(8) \ge 12$
   - **Asymptotic scaling `[proved]`**: De Sa fails while $n \lesssim ((m + \sqrt{m})/\pi)^2 \approx m^2/\pi^2$ (about $\pi^2/2 \approx 4.93\times$ sharper than Zhong's $2\lceil m/2\rceil^2$).

---

## PART 1: Lean 4 architecture for `AutoMath/RechtRe6`
- **Orbit-pattern algebra over $\mathbb{Z}[n]$** (Route A / Route C, NOT Route B — formalizing Zhong is 4k–10k lines + imported Johnson-scheme theorems!).
- Key kernel-friendly rules for `< 4 GB` RAM & standard 3 axioms (`propext`, `Classical.choice`, `Quot.sound`):
  1. Work purely in $\mathbb{Z}[n]$ (`List Int`, dense low-to-high) after clearing denominators — NO `Rat` inside kernel reductions!
  2. Structural recursion ONLY (`List.foldr`, `Nat.rec`) — avoid `WellFounded.fix` in kernel `decide`.
  3. NEVER use `native_decide` (adds `Lean.ofReduceBool`). Use plain `decide` in isolated data modules (1 module per block so peak RAM stays small).
  4. Prove `evalPat` + `expand` soundness ONCE (`O(f^* g f) = \sum_p \text{coeff}_p(n) O(p)`), so Lean NEVER expands $n^6$ matrix terms!
  5. Positivity of $d_r(n) = p(s)$ ($s = n - n_0$): store in shifted basis and check all coefficients $\ge 0$ via `decide`.
  6. `Matrix.Norms.L2Operator` bridge: `-I <= H <= I, H Hermitian => ||H|| <= 1` via `IsHermitian.spectral_theorem` or `StarOrderedRing` (`MatrixOrder`).

---

## PART 2: Exact Counterexamples for `Counterexample.lean`
- `(6,6)` lower: $2\times 2$ Bloch octahedron $A_j = 2P_j$, $\sum_\sigma \prod A = -768 I_2 \implies W_{6,6} = -\frac{16}{15} I_2$ (720 products of $2\times 2$ Gaussian-integer matrices checked by `decide`!).
- `(6,6)` upper: $3\times 3$ spin-1 octahedron $B_j = 2P_j, A_j = \frac32 B_j$, $\sum_\sigma \prod B = 64 I_3 \implies W_{6,6} = +\frac{81}{80} I_3$.
- `(6,7)` lower (and ALL De Sa rows `(6,6), (6,7), (7,7..9), (8,8..11)`): proved in 200–300 lines of Lean induction using the exact De Sa step matrix $\begin{pmatrix} 1 & -\kappa/n \\ \kappa n & 1 \end{pmatrix}$ with rational $\kappa = 2/5$ at `(6,7)`!
