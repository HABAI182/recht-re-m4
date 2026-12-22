# Conjecture Contract — Project `recht_re4`

Revised 2026-12-21 against the primary sources in `papers/1202.4184_src/` and `papers/2612.13728_src/`.

## 1. Target statement (frozen in `AutoMath/RechtRe4/Statement.lean`)

> For every integer $n \ge 4$, every dimension $d \ge 1$, and all $d \times d$ complex Hermitian positive semidefinite matrices $A_1, \dots, A_n$,
> $$\left\|\frac{1}{n(n-1)(n-2)(n-3)} \sum_{\substack{1 \le i_1, i_2, i_3, i_4 \le n \\ \text{pairwise distinct}}} A_{i_1} A_{i_2} A_{i_3} A_{i_4}\right\|_{\mathrm{op}} \le \left\|\left(\frac{1}{n}\sum_{i=1}^n A_i\right)^4\right\|_{\mathrm{op}}.$$

The norm is the operator norm induced by the Euclidean norm on $\mathbb{C}^d$.

**Equivalent form.** Let $P = \sum_i A_i$, let $S_4$ be the sum over distinct quadruples, and let $c_n = n(n-1)(n-2)(n-3)/n^4$. The target is equivalent to
$$-c_n I \preceq S_4(A_1,\dots,A_n) \preceq c_n I \quad \text{for all } A_i \succeq 0 \text{ with } \textstyle\sum_i A_i \preceq I.$$
- $S_4$ is Hermitian, because reversing a quadruple permutes the sum. Also $\|P^4\| = \|P\|^4$, because $P \succeq 0$.
- If $P \ne 0$, replace $A_i$ by $A_i/\|P\|$; both sides of the target are homogeneous of degree 4. If $P = 0$, then every $A_i = 0$ and both sides are 0.

## 2. What arXiv:1202.4184 says (`papers/1202.4184_src/amgm-tr.tex`)

Source title: "Beneath the valley of the noncommutative arithmetic-geometric mean inequality: conjectures, case-studies, and consequences". Zhao's bibliography lists the COLT 2012 paper under the title "Toward a Noncommutative Arithmetic-Geometric Mean Inequality: Conjectures, Case-studies, and Consequences".

The conjecture is at lines 226–234 (label `conj:ncamgm`). The paper's $k$ is our $m$. It asserts **two** inequalities for positive semidefinite $A_1,\dots,A_n$:

1. **`bias-conj`**: $\bigl\|\mathbb{E}_{\mathrm{wo}}[\prod_{j=1}^k A_{i_j}]\bigr\| \le \bigl\|\mathbb{E}_{\mathrm{wr}}[\prod_{j=1}^k A_{i_j}]\bigr\|$. The paper notes that the right-hand matrix equals $(\frac1n\sum_i A_i)^k$. **With $k = 4$ this is the target.**
2. **`weak-variance-conj`**: $\bigl\|\mathbb{E}_{\mathrm{wo}}[\prod_{j=1}^k A_{i_{k-j+1}} \prod_{j=1}^k A_{i_j}]\bigr\| \le \bigl\|\mathbb{E}_{\mathrm{wr}}[\prod_{j=1}^k A_{i_{k-j+1}} \prod_{j=1}^k A_{i_j}]\bigr\|$. For $k = 4$ the products are $A_{i_4}A_{i_3}A_{i_2}A_{i_1}A_{i_1}A_{i_2}A_{i_3}A_{i_4}$, of degree 8. **This is NOT the target, and the target is not claimed to imply it.**

The discussion section also poses a third, stronger inequality as a question (`variance-conj`): $\mathbb{E}_{\mathrm{wo}}\|\prod_j A_{i_j}\|^2 \le \|\frac1n\sum_i A_i\|^{2k}$. The paper says it would imply both inequalities above. It is also not the target.

How the target reads the paper:
- $\mathbb{E}_{\mathrm{wo}}$ has the factor $(n-k)!/n!$ and a sum over "$j_1 \ne j_2 \ne \dots \ne j_k$", described as sampling without replacement. This means pairwise distinct indices, and the factor is one over the number of such tuples.
- The conjecture writes only $\|\cdot\|$. The surrounding proofs call it the operator norm (proof of `prop:worst-case`).
- The conjecture does not say whether the matrices are real or complex; the paper's examples and transposes are real. The target covers complex Hermitian matrices, which include the real symmetric ones, and a real matrix has the same operator norm on $\mathbb{R}^d$ and $\mathbb{C}^d$.

## 3. Status of the first inequality, by product length $m$

Only claims supported by the files here, or proved here, are listed.

- **$m = 2$**: arXiv:1202.4184 proves both inequalities for $n = 2$ (`prop:two-matrices`) and says no proof was known for $n \ge 3$. For the first inequality with $m = 2$ and all $n \ge 2$ there is a short proof. Scale to $P \preceq I$. Then $\sum_{i\ne j}A_iA_j = P^2 - \sum_i A_i^2$.
  - Upper bound: $\sum_i A_i^2 \succeq P^2/n$, so the sum is $\preceq (1-\frac1n)P^2 \preceq (1-\frac1n)I$.
  - Lower bound: $A_i \preceq I$ gives $A_i^2 \preceq A_i$, so $\sum_i A_i^2 - P^2 \preceq P - P^2 \preceq \frac14 I \preceq (1-\frac1n)I$.
- **$m = 3$**: Zhao's introduction says that products of two and three matrices "admit positive results", citing Recht–Ré, Israel–Krahmer–Ward and Zhang. The exact range of $n$ is not stated in our files. **Unverified: "proved for all $n \ge 3$".**
- **$m = 4$**: Zhao's introduction says that Lai and Lim's computation verified $(m,n) = (4,4)$ and $(4,5)$, and that the general $m = 4$ case remains open. So $n = 4$ and $n = 5$ were **not** open. Zhao disproves only Zhang's stronger four-matrix estimate; Zhao's quadruple satisfies the $(4,4)$ inequality strictly.
- **$m = 5$**: Zhao's introduction says that Lai and Lim showed the conjecture fails at product length five. Our own numerical search also finds violations at $n = m = 5$ (`workspace/logs/gpu_m5.log`).
- **$m \ge 6$**: our files contain no statement. **Unverified: "disproved for all $m \ge 5$" and "$m = 4$ is the sole remaining open case".**

**Before any publication or novelty claim**: do an online literature search and read the Lai–Lim, Israel–Krahmer–Ward and Zhang papers directly. Web search was denied in every session so far, including this one. Statements above about those papers are second-hand, through Zhao's introduction.

## 4. Project status

- **Disproof search**: closed. None was found, and the certificates below exclude a counterexample.
- **Proof**: explicit sum-of-squares certificates for both signs, for all $n \ge 4$ (`workspace/step1_proof_blueprint.md`, `workspace/certificate_exact.json`). Two referee rounds passed with no blocking issues.
- **Lean**: the statement is frozen; its hash is in `workspace/statement_freeze.json`. `Solution.lean` has not been started.
- **What a finished proof would settle**: the first Recht–Ré inequality for $m = 4$ and all $n \ge 4$. It would not settle the second inequality at $k = 4$, so do not describe it as resolving the whole conjecture for $m = 4$.

## 5. Rules

- `Statement.lean` must not change after the freeze.
- Keep all files inside `D:\AutoMath\recht_re4`.
