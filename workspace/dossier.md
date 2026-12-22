# Research Dossier — Project `recht_re4` (Recht–Ré Conjecture, $m = 4$)

## 1. Exact Mathematical Formulation & Equivalence
Let $A_1, \dots, A_n \in \mathbb{H}_+^d$ be $d \times d$ Hermitian positive semidefinite matrices ($n \ge 4$). Define
$$P_1 = \sum_{i=1}^n A_i, \qquad S_4(A_1, \dots, A_n) = \sum_{\substack{1 \le i_1, i_2, i_3, i_4 \le n \\ \text{distinct}}} A_{i_1} A_{i_2} A_{i_3} A_{i_4}.$$
Notice $S_4^* = S_4$ (reversing every 4-tuple of distinct indices gives a bijection of the sum!).
Hence $\|S_4\|_{\mathrm{op}} = \max\bigl(\lambda_{\max}(S_4),\, -\lambda_{\min}(S_4)\bigr)$, and scaling $P_1 \preceq I$ gives two exact Loewner inequalities:
- **(U4 — Upper Bound)**: $S_4(A_1, \dots, A_n) \preceq c_n\, I$ for all $A_i \succeq 0$ with $\sum_{i=1}^n A_i \preceq I$, where $c_n = \frac{n(n-1)(n-2)(n-3)}{n^4}$.
- **(L4 — Lower Bound)**: $-S_4(A_1, \dots, A_n) \preceq c_n\, I$ for all $A_i \succeq 0$ with $\sum_{i=1}^n A_i \preceq I$.
Note: at $n = 4$, $c_4 = \frac{24}{256} = \frac{3}{32} = 0.09375$; as $n \to \infty$, $c_n \to 1$.

### Fast $O(n)$ Inclusion-Exclusion Formula for $S_4$ (Essential for Large-$n$ GPU Search & Algebra!)
By exact noncommutative inclusion-exclusion on $(i_1, i_2, i_3, i_4)$ (verify every coefficient in Python before using!!):
$$P_1^4 = \sum_{i,j,k,\ell} A_i A_j A_k A_\ell$$
decomposes cleanly by the 15 set partitions of $\{1, 2, 3, 4\}$ (Bell number $B_4 = 15$):
- 1 partition of type $(1,1,1,1)$: $S_4$
- 6 partitions of type $(2,1,1)$: pairs $\{12\}, \{23\}, \{34\}, \{13\}, \{24\}, \{14\}$
- 3 partitions of type $(2,2)$: $\{12|34\}, \{13|24\}, \{14|23\}$
- 4 partitions of type $(3,1)$: $\{123|4\}, \{124|3\}, \{134|2\}, \{234|1\}$
- 1 partition of type $(4)$: $\sum_i A_i^4$.
Crucially, **ALL 14 non-distinct terms** can be computed in $O(n)$ or $O(n^2)$ matrix multiplications (only the alternating term $\sum_i A_i P_1 A_i P_1$ vs $\sum_{i,j} A_i A_j A_i A_j$ needs $O(n^2)$ — wait: $\sum_{i,j} A_i A_j A_i A_j$ for rank-1 $A_i = v_i v_i^*$ is ALSO $O(n^2 d)$ via Gram matrix $G_{ij} = \langle v_i, v_j \rangle$!).

### Rank-1 Reduction Insight (Check Whether Extremizers Are Rank-1!)
If $A_i = v_i v_i^*$ are rank-1 PSD matrices, let $V = [v_1, \dots, v_n] \in \mathbb{C}^{d \times n}$ and $G = V^* V \in \mathbb{H}_+^n$ (the $n \times n$ Gram matrix!).
- Then $P_1 = V V^*$ has the SAME nonzero eigenvalues as $G$!
- And $S_4 = V M_4(G) V^*$ where $(M_4(G))_{i, \ell} = \sum_{\substack{j, k \text{ distinct from } i,\ell \\ j \neq k}} G_{ij} G_{jk} G_{k\ell}$ for $i \neq \ell$, and $0$ on the diagonal!!
- **HOLD ON — CHECK THAT!!**
  - For rank-1 $A_i = v_i v_i^*$, $S_4$ is an $n \times n$ matrix function of the **SINGLE PSD matrix $G \succeq 0$** (with $G \preceq I_n$ corresponding to $P_1 = V V^* \preceq I_d$!!):
    $$S_4(v_1 v_1^*, \dots, v_n v_n^*) = V M_4(G) V^* \quad \text{has the EXACT SAME nonzero spectrum as } G^{1/2} M_4(G) G^{1/2}!!$$
  - Even better: by **splitting** any higher-rank matrix $A_i = \sum_{r} v_{i,r} v_{i,r}^*$, wait — splitting $A_i$ into multiple rank-1 matrices increases $n$ (changing $c_n$), so for fixed $n$ higher rank $r \ge 2$ is STRICTLY more general than rank-1! ALWAYS test **BOTH** rank-1 (super fast, huge $n$!) **AND** full-rank $d \times d$ PSD matrices ($d = 2, 3, 4, 5, 6$, real AND complex!)!

## 2. Dual Attack Roadmap
1. **Phase 1A — Read `papers/2612.13728_src/`** (Jinze Zhao, Dec 2026) completely to absorb all exact 2026 context, notation, and how rank-1 $2 \times 2$ matrices broke Zhang's 4-matrix sub-conjecture by factor $1 + \sqrt{2}$! Also verify the **exact Lai–Lim $m = 5$ counterexample** mechanism (why does $m = 5$ fail, and does its mechanism come anywhere near $m = 4$?).
2. **Phase 1B — Path A: Massively Parallel RTX 5060 GPU Counterexample Hunt (`src/probe_gpu_rr4.py`)**:
   - Optimize **BOTH** upper ratio $R_+(A) = \lambda_{\max}(S_4) / (c_n \|P_1\|_{\mathrm{op}}^4)$ AND lower ratio $R_-(A) = -\lambda_{\min}(S_4) / (c_n \|P_1\|_{\mathrm{op}}^4)$!
   - Sweep across:
     - **Real symmetric AND complex Hermitian PSD** matrices ($A_i = L_i L_i^*$),
     - $n \in \{4, 5, 6, 7, 8, 10, 12, 16, 20, 30, 50\}$,
     - Dimensions $d \in \{2, 3, 4, 5, 6, 8\}$ and ranks $r \in \{1, 2, d\}$,
     - Including **block-diagonal / circulant / equiangluar tight frames (ETF) / SIC-POVM / roots-of-unity / complex phase-shifted rank-1 vectors** AND **10,000+ parallel GPU Adam + L-BFGS restarts**!
   - Also check the **exact $m = 5$ benchmark first** on GPU to confirm our optimizer EASILY finds $R_5 > 1$ for $m = 5$ (proving our optimizer has genuine counterexample-finding power and isn't getting trapped in trivial local maxima!).
3. **Phase 1C — Path B: Noncommutative SOS (NC-SOS) & Operator-Algebraic Proof Attack (`src/probe_ncsos_rr4.py`)**:
   - Inspect ALL extremal configurations where $R_+(A) \to 1$ or $R_-(A) \to 1$ (if no counterexample is found!):
     - What is the EXACT maximum of $R_-(A)$ (does $-\lambda_{\min}(S_4)$ even come close to $c_n$, or is it bounded far below $c_n$ — e.g. $0.5 c_n$?!)?
     - Where does $R_+(A) = 1$ occur (ONLY when all $A_i$ are equal $A_1 = \dots = A_n$, OR are there nontrivial noncommuting extremizers with $R_+(A) = 1$?!)?
   - Test **Noncommutative Sum-of-Squares (NC-SOS) SDP** for $n = 4$ (and symmetric-group $S_n$-invariant NC-SOS for ALL $n \ge 4$!!):
     - Write $c_n P_1^4 - S_4$ (Wait: CAREFUL! Does $S_4 \preceq c_n P_1^4$ hold in the **Loewner order**, or ONLY in **operator norm** $\|S_4\|_{\mathrm{op}} \le c_n \|P_1\|_{\mathrm{op}}^4$?! Check BOTH immediately in Python!! Remember: if $P_1 = I$ (i.e. $A_1 + \dots + A_n = I$), then $P_1^4 = I$, so on the slice $\sum A_i = I$, Loewner order $S_4 \preceq c_n I$ IS **EQUIVALENT** to operator norm $\|S_4\|_{\mathrm{op}} \le c_n \|P_1\|_{\mathrm{op}}^4$ for $P_1 = I$ — AND wait: does $\sum A_i \preceq I$ reduce to $\sum A_i = I$ by adding a positive slack $A_0 = I - \sum A_i \succeq 0$?! YES!! Setting $A_0 = I - \sum_{i=1}^n A_i \succeq 0$, the constraint is purely $A_0, A_1, \dots, A_n \succeq 0$ and $A_0 + A_1 + \dots + A_n = I$!!).
     - **WAIT A SECOND — READ THAT AGAIN!!**
       - Because $P_1 \preceq I \iff \exists A_0 \succeq 0$ with $A_0 + \sum_{i=1}^n A_i = I$, the **ENTIRE $m = 4$ Recht–Ré inequality** (for fixed $n$) is **100% EQUIVALENT** to a **homogeneous degree-4 noncommutative polynomial** $F_n^{\pm}(A_0, A_1, \dots, A_n) := c_n (A_0 + \sum_{i=1}^n A_i)^4 \mp S_4(A_1, \dots, A_n)$ being **positive semidefinite on ALL tuples of PSD matrices $A_0, A_1, \dots, A_n \succeq 0$**!!
       - **WAIT**: Check whether $c_n (A_0 + P_1)^4 \mp S_4(A_1, \dots, A_n) \succeq 0$ in **Loewner order** is STRONGER than (implies!) operator norm, OR EVEN EQUIVALENT?!
       - Let's verify: if $c_n (A_0 + P_1)^4 - S_4 \succeq 0$ holds for all $A_i \succeq 0$, then setting $A_0 = \|P_1\|_{\mathrm{op}} I - P_1 \succeq 0$ gives $(A_0 + P_1)^4 = \|P_1\|_{\mathrm{op}}^4 I$, so $S_4 \preceq c_n \|P_1\|_{\mathrm{op}}^4 I$!!
       - **AND CONVERSELY!!** Wait: if $A_0 + P_1 = I$ (normalized!), then $(A_0 + P_1)^4 = I$, so $S_4 \preceq c_n (A_0 + P_1)^4$ on the slice $A_0 + P_1 = I$ IS **LITERALLY NECESSARY AND SUFFICIENT** for Recht–Ré! (And by conjugating by $T^{-1/2}$ where $T = A_0 + P_1 \succ 0$? Wait: $(T^{-1/2} A_i T^{-1/2})$ does NOT preserve products $A_i A_j$ unless $T$ commutes — so Loewner on the slice $A_0 + P_1 = I$ is the EXACT equivalence, while homogeneous $c_n(A_0 + P_1)^4 \mp S_4 \succeq 0$ is a slightly stronger sufficient condition — test BOTH in Python/SDP immediately!!).
       - **EVEN BETTER**: In the NC-SOS SDP on the quotient algebra $\mathbb{R}\langle A_0, A_1, \dots, A_n \rangle / (A_0 + \sum A_i - 1)$ with PSD generators $A_i = X_i^* X_i$ (so degree-4 in $A_i$ is degree-8 in $X_i$, or degree-2 in $A_i$ with quadratic module $\sum W^* W + \sum W_i^* A_i W_i + \sum W_{ij}^* A_i A_j \dots$!!), because of **$S_n$-symmetry**, the NC-SOS SDP for $n = 4$ (and **parameterized $S_n$-invariant NC-SOS for ALL $n \ge 4$ simultaneously!!**) is **TINY** (literally a $20 \times 20$ to $100 \times 100$ SDP!!)!
       - **IF THAT SDP IS FEASIBLE**, we round the Gram matrix to **EXACT RATIONALS** and get a **10-LINE, 100% ELEMENTARY, ZERO-GAP, LEAN-4-READY PROOF OF THE FINAL OPEN CASE OF RECHT–RÉ!!**
