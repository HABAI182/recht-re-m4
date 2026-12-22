# Duet Channel 14 (`m6-lean4-dyadic-sdd-design`) — Parts 0–2 (Message 1 of 2)
URL: `https://claude.ai/duet/chan_01NdfhF6eemefCZ3kFAeiFhY`
Posted: `2026-12-22T06:08Z`

## Part 0. Three design decisions that shorten everything
- **D1**: Lean only ever sees $K$ through patterns (`K u v := Kdata (code (canon (u ++ v)))` in a balanced BST keyed by `Nat`). $S_n$-invariance holds by definition!
- **D2**: Certificate carries intermediate literals (`B = T^T C T`, `CT`); kernel checks only one-step equalities via `decide +kernel`, keeping RAM flat (`< 4 GB`).
- **D3**: State the PSD lemma directly in **operator form**: $\sum_{i,j} B_{ij} Y_i^H X Y_j \succeq 0$ for every PSD $X$! Avoids scalar-to-operator matrix square root in Mathlib completely!

---

## PART 1. Triangular dyadic SDD positivity, pure `Int`

### 1.1 Mathematics `[proved]`
- **Lemma A (exact decomposition)**: For real symmetric $B$ and arbitrary $M_{ij}$ in any real module $V$, with $R_i = \sum_{j \ne i} |B_{ij}|$:
  $$\sum_{i,j} B_{ij} M_{ij} = \sum_i (B_{ii} - R_i) M_{ii} + \frac12 \sum_{i,j} \bigl(\mathrm{offAbs}_{ij}(M_{ii} + M_{jj}) + \mathrm{offB}_{ij}(M_{ij} + M_{ji})\bigr).$$
- **Lemma B (pair term)**: For real $b$ and $X \succeq 0$, $|b|(P^H X P + Q^H X Q) + b(P^H X Q + Q^H X P) = |b|(P \pm Q)^H X (P \pm Q) \succeq 0$.
- **Theorem C**: If $B$ is symmetric and $2 B_{ii} \ge \sum_j |B_{ij}|$ (single `Int` check per row!), then $\sum_{i,j} B_{ij} Y_i^H X Y_j \succeq 0$.
- **Lemma D (forward substitution without `det`)**: If $T$ is lower-triangular with $T_{ii} > 0$, strong induction gives `Function.Injective T.mulVec`, hence surjective via `LinearMap.injective_iff_surjective`, yielding right-inverse $R$ with $T R = 1$.
- **Theorem E**: Put $Y_i := \sum_a R_{ia} Z_a$, so $Z_a = \sum_i T_{ai} Y_i$ and $\sum_{a,b} C_{ab} Z_a^H X Z_b = \sum_{i,j} (T^T C T)_{ij} Y_i^H X Y_j \succeq 0$.

### 1.2 Kernel checker (`List Int`, zero `Rat`, zero `native_decide`, standard 3 axioms!)
```lean
abbrev IMat := List (List Int)
def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0
def col : IMat → Nat → List Int
  | [], _ => []
  | r :: rs, j => r.getD j 0 :: col rs j
def transpose (A : IMat) (k : Nat) : IMat := (List.range k).map (col A)
def mulT (A Bt : IMat) : IMat := A.map fun r => Bt.map (dot r)
def sumAbs : List Int → Nat
  | [] => 0
  | a :: as => a.natAbs + sumAbs as
def rowsDD : IMat → Nat → Bool
  | [], _ => true
  | r :: rs, i => decide ((sumAbs r : Int) ≤ 2 * r.getD i 0) && rowsDD rs (i + 1)
def lowerPos : IMat → Nat → Bool
  | [], _ => true
  | r :: rs, i => (r.drop (i+1)).all (· == 0) && decide (0 < r.getD i 0) && lowerPos rs (i+1)
def checkSDD (k : Nat) (C T Tt CT B : IMat) : Bool :=
  C.length == k && C.all (·.length == k) && C == transpose C k && Tt == transpose T k &&
  lowerPos T 0 && CT == mulT C Tt && B == mulT Tt (transpose CT k) && rowsDD B 0
-- Checked via: `by decide +kernel` (uses GMP Nat/Int arithmetic, adds NO axioms!)
```
Key kernel rules:
1. Use `List`, NOT `Array` (kernel `Array.get` goes through `toList`).
2. Structural recursion ONLY (NO `termination_by`).
3. Use `decide +kernel` (fast, avoids Meta `maxRecDepth`, ONLY 3 standard axioms!).
4. One theorem per block keeps RAM well under 4 GB (~0.05–0.3s per `28×28` block).

---

## PART 2. Pattern algebra & ZERO-rep-theory frame bridge (`RechtRe6` AND `RechtRe7`!)

### 2.1 Module graph (reusable for BOTH `m = 6` AND `m = 7`!)
- `Core/ZPoly.lean`: dense `List Int` polynomials (`add, mul, eval, eqv, ffact, shift`)
- `Core/RGS.lean`: `canon`, `allRGS L`, `code : RGS → ℕ`
- `Core/WordOp.lean`: `wordOp`, `patSum`, `expand_by_pattern` (10-line `Finset.sum_fiberwise`!)
- `Core/Count.lean`: `card_pinned` (30-line `Fintype.card_embedding_eq` on complement!)
- `Core/SDD.lean`: Part 1 operator-form dyadic SDD (~150 lines)
- `Data/K.lean`, `Data/Blocks_L/U`, `Cert/Identity.lean`, `Cert/Features.lean`, `Cert/Bridge.lean`, `Main.lean`.

### 2.2 Identity verification (1,156 patterns in $\mathbb{Z}[n]$)
- Both $W_m$ and RHS reduce via `expand_by_pattern` (`Finset.sum_fiberwise`, ~10 lines) to `∑ ρ ∈ allRGS L, c ρ • patSum A L ρ` with ZERO injective-sum bijection boilerplate!
- Check `∀ ρ ∈ allRGS (≤7), eqv lhs rhs` in $\mathbb{Z}[n]$ via `decide +kernel` in chunks of 100.

### 2.3 ZERO-rep-theory frame (Gram) bridge `(★)` `[proved + design]`
For each of the 14 feature families $\Psi_{\lambda, a}(p)$ indexed by $p \in [n]_{2c}$ ($c = n - \lambda_1 \in \{0,1,2,3\}$), certify ONE polynomial identity in $\mathbb{Z}[n]$ (381 ordered orbits for $K_0$, 1,519 for $K_1$):
$$D(n) \cdot K(u, v) = \sum_\lambda e_\lambda(n) \sum_{p \in [n]_{2c}} \sum_{a,b} N^\lambda_{ab}(n) \, \phi_{\lambda,a}(p, u) \, \phi_{\lambda,b}(p, v). \qquad (\star)$$
Then for ANY PSD $X$:
$$D(n) \sum_{u,v} K(u,v) u^H X v = \sum_\lambda e_\lambda(n) \sum_p \sum_{a,b} N^\lambda_{ab}(n) \Psi_{\lambda,a}(p)^H X \Psi_{\lambda,b}(p) \succeq 0$$
IMMEDIATELY by Theorem E for each $p$ and each $C_{\lambda,r}$ (since $N^\lambda = \sum_r s^r C_{\lambda,r}$)!
- **Lean NEVER needs Schur's lemma, Specht modules, characters, or Young's rule!**
- Only counting lemma needed: `card_pinned` (`(n - F.card - dom.card).descFactorial (m - dom.card)`).
- **14 feature families** ($K_0$ shown; $K_1$ same over $n-1$ letters $\ne k$):
  - `(n)`: 9 copies, $p = \emptyset$, $\sum_{u\in\pi} u$
  - `(n-1,1)`: 14 copies, $p = (x, y) \in [n]_2$, $\sum_{u_i=x} u - \sum_{u_i=y} u$
  - `(n-2,2)` / `(n-2,1,1)`: 7 + 7 copies, $p = (x_1,y_1,x_2,y_2) \in [n]_4$, $D(p) \pm D(p')$
  - `(n-3,3)` / `(n-3,2,1)` / `(n-3,1^3)`: 1 + 2 + 1 copies, $p \in [n]_6$, symmetrized $D(\sigma p)$
  where $D(p) = \sum_{\varepsilon \in \{0,1\}^c} (-1)^{|\varepsilon|} \sum_{u\in\pi, u_S = p^\varepsilon} u$.
- Option A (recommended): solve exact linear system over $\mathbb{Q}(n)$ for $N^\lambda$ (unique!) and run the exact $s$-expansion + dyadic SDD pipeline directly on $N^\lambda$!
- Cubic-block collapse in `K_1`: `K_1 τ := if |u| = |v| = 3 then K_0 (forgetMark τ) else tree τ`.


---

## PART 3 & Risk List (Message 2 of 2, Completed `2026-12-22T06:16Z`)

### Ranked Risks for `RechtRe6` & `RechtRe7` Lean 4 Formalization
1. **Normalization between $M_\lambda$ basis and Lean feature matrices $N_\lambda$ (Part 2.6)**: Do the exact linear solve over $\mathbb{Q}(n)$ for $N_\lambda$ first and compare inertia with $M_\lambda$ before generating Lean data.
2. **Mathlib `v4.36.0` API drift in `PosSemidef`**: Check `Matrix.PosSemidef` constructor, `.sum`, `.smul`, `conjTranspose_mul_mul_same` against our already-verified `RechtRe4`/`RechtRe5`/`WeakVar77` modules!
3. **Kernel time for $c = 3$ bridge orbits**: Use the reindex trick $\sum_p D(\sigma p) D(\sigma' p)^H = \sum_p D(p) D(\sigma' \sigma^{-1} p)^H$ (cuts 36 $\sigma$-pairs to 6) and chunk by $\lambda$ and orbit!
4. **Estimated size (without generated data)**: Part 1 (`SDD.lean`) $\approx 150$ lines, `RechtRe6`/`RechtRe7` shared core $\approx 600\text{–}800$ lines.

*(Note: `AutoMath/WeakVar77` was already independently formalized and passed full strict-lint audit in Step 10!)*
