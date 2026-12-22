# The Recht–Ré inequality for products of four matrices

## The result

Let $A_1,\dots,A_n$ be complex Hermitian positive semidefinite $d\times d$ matrices and let $\|\cdot\|$ be the operator norm.

**Theorem.** For every $n\ge 4$ and every $d\ge 1$,

$$
\Bigl\|\frac{1}{n(n-1)(n-2)(n-3)}\sum_{i,j,k,l\ \text{distinct}}A_iA_jA_kA_l\Bigr\|\ \le\ \Bigl\|\Bigl(\frac1n\sum_{i=1}^nA_i\Bigr)^4\Bigr\| .
$$

Real symmetric matrices are a special case. The same proof works for positive elements of any unital $C^*$-algebra.

This is the first of the two inequalities conjectured by Recht and Ré ([arXiv:1202.4184](https://arxiv.org/abs/1202.4184)), for products of length $m=4$. Their second inequality has degree 8 for $m=4$. It is not proved here.

## What was known

The inequality compares sampling without replacement (left side) with sampling with replacement (right side), for products of length $m$ taken from $n$ matrices.

| Length | Status |
|---|---|
| $m=2,3$ | True for all $n\ge m$ (Lai and Lim, [arXiv:2006.01510](https://arxiv.org/abs/2006.01510)). Zhang had proved $m=3$ for $n$ a multiple of 3 ([arXiv:1411.5058](https://arxiv.org/abs/1411.5058)). |
| $m=4$, $n=4,5$ | Numerical semidefinite programming by Lai and Lim is consistent with the inequality. No exact certificate was given. |
| $m=4$, $n=6$ | Not covered by the results cited here. |
| $m=4$, $n\ge7$ | True by Zhong ([arXiv:2610.04874](https://arxiv.org/abs/2610.04874)). |
| $m=5$, $n=5$ | False (Lai and Lim). |

Three comments on this table:

- Zhong's main theorem assumes $n\ge2\lceil m/2\rceil^2$, which gives $n\ge8$ for $m=4$. A second criterion in the same paper, $n\sin^2\frac{\pi}{2m}\ge\lceil m/2\rceil-1$, also covers $n=7$, since it reads $n\ge4+2\sqrt2=6.82\ldots$ for $m=4$.
- Israel, Krahmer and Ward ([arXiv:1411.0333](https://arxiv.org/abs/1411.0333)) proved a different inequality for $m\le3$, in which the norms are taken inside the sums.
- Zhang proposed a stronger estimate for blocks of four products as a route to $m=n=4$. Zhao ([arXiv:2612.13728](https://arxiv.org/abs/2612.13728)) disproved that estimate: it fails by the factor $1+\sqrt2$ for four rank-one $2\times2$ matrices. The inequality for $m=4$ itself is not affected.

The theorem above settles $n=4,5,6$ with an exact proof. For $n\ge7$ it gives a different proof of a known result. One formula covers all $n\ge4$.

## Step 1: two operator inequalities

Write $S_4$ for the sum over distinct quadruples and

$$c_n=\frac{(n-1)(n-2)(n-3)}{n^3}.$$

It is enough to show that $\sum_iA_i\le I$ implies $-c_nI\le S_4\le c_nI$. To see this, let $P=\sum_iA_i$ and $\lambda=\|P\|$.

- If $\lambda=0$, then $0\le A_i\le P=0$, so all $A_i$ vanish and both sides are $0$.
- If $\lambda>0$, apply the statement to $A_i/\lambda$. This gives $-c_n\lambda^4I\le S_4\le c_n\lambda^4I$.

Reversing a quadruple permutes the distinct quadruples, so $S_4$ is Hermitian and $\|S_4\|\le c_n\lambda^4=c_n\|P^4\|$. Division by $n(n-1)(n-2)(n-3)$ gives the theorem.

## Step 2: an identity with positive terms

Introduce the slack variable $A_0=I-\sum_{i\ge1}A_i\ge0$. For $\varepsilon=1$ and for $\varepsilon=-1$ there is an identity

$$
c_nI-\varepsilon S_4=\mathcal B_0+\frac1n\sum_{k=1}^n\mathcal B_k ,
$$

in which $\mathcal B_k$ is a combination of terms $X^*A_kY$ with polynomials $X,Y$ of degree at most two. For $k\ge1$ let $x,y,z,w$ run through the indices different from $k$. The polynomials form three groups:

1. **Invariant sums:** $I$, $\sum_xA_x$, $\sum_xA_kA_x$, $\sum_xA_xA_k$, $\sum_{x\ne y}A_xA_y$, with a symmetric $5\times5$ coefficient matrix $t$.
2. **Centered families:** $A_x$, $A_kA_x$, $A_xA_k$, $\sum_{y\neq x}A_xA_y$, $\sum_{y\neq x}A_yA_x$, each minus its mean over $x$, with a symmetric $5\times5$ matrix $s$.
3. **Two-row terms:** $f=(A_x-A_z)(A_y-A_w)+(A_y-A_w)(A_x-A_z)$ for distinct $x,y,z,w$, with one weight $\rho_1$.

For $k=0$ only words of length $0$ and $2$ are needed, with $2\times2$ matrices $g$, $h$ and a weight $\rho_0$. The three groups correspond to three irreducible representations of the symmetric group, so there are no mixed terms between them.

All coefficients are rational functions of $n$. For the upper bound, for instance,

$$
g=\begin{pmatrix}\dfrac{(n-1)(n-2)(n-3)}{n^3}&\dfrac{n^2-6n+11}{2n^2}\\[2mm]\dfrac{n^2-6n+11}{2n^2}&\dfrac{2n-7}{n}\end{pmatrix},\qquad
\rho_0=\frac{n-3}{2n(n-1)(n-2)},\qquad \rho_1=\frac1{2(n-2)} .
$$

The paper lists all entries for both signs.

**The case $n=4$.** For $k\ge1$ only three indices differ from $k$, so there are no four distinct indices and the two-row sum is empty. The weight $\rho_1$ stays finite, so nothing has to be interpreted as $0/0$.

**Why the identity holds.** Expand the right side into words and use $A_0=I-\sum A_k$. The coefficient of a word depends only on which of its letters are equal. Words longer than five letters do not occur. Up to renaming and reversal, 30 patterns give a nontrivial condition, and each condition is an identity between two rational functions of $n$. The pattern $aba$, for example, gives

$$2n\,g_{01}=2t_{03}+t_{11}+\frac{s_{00}}{n-1}.$$

For the upper bound, multiplication by $n(n-1)$ turns both sides into $n^3-7n^2+17n-11$. The sign $\varepsilon$ enters only through the pattern $abcd$.

## Step 3: positivity

If a real symmetric matrix is written as $G=\sum_qD_q\ell_q\ell_q^{\mathsf T}$ with $D_q\ge0$, then

$$\sum_{i,j}G_{ij}X_i^*A_kX_j=\sum_qD_q\,Y_q^*A_kY_q\ge0,\qquad Y_q=\sum_i(\ell_q)_iX_i .$$

So it suffices to factor the matrices $g,h,t,s$ by symmetric Gaussian elimination, $G=LDL^{\mathsf T}$, and to check the signs of the pivots. Put $s=n-4\ge0$. Every pivot is a quotient of two polynomials in $s$. With one exception, all coefficients of these polynomials are nonnegative and the constant terms are positive.

The exception occurs in the matrix $g$ for the lower bound. Its second pivot has the numerator

$$p(s)=175s^4+s\,(400s^2-1534s+2288)+911,$$

and one line settles it:

$$1600\,(400s^2-1534s+2288)=(800s-1534)^2+1307644 .$$

Hence $p(s)\ge911$ for $s\ge0$. Three of the $5\times5$ matrices are singular, with explicit kernel vectors. One of these kernels reflects the equality case $A_1=\dots=A_n$. This completes the proof.

## Formal verification

The theorem for matrices has been proved in Lean 4 (version 4.36.0) with Mathlib, for all $n\ge4$, all $d\ge1$ and complex Hermitian matrices with the Euclidean operator norm. The formal proof uses only the standard axioms: propositional extensionality, choice, and quotient soundness. It has four parts:

- the certificate with its exact rational entries;
- the identity, proved in an arbitrary real algebra and for symbolic $n$, by comparing words of each length;
- the positivity of the matrices, through explicit rank-one decompositions with $n=s+4$;
- the reduction of Step 1, including the case $\sum A_i=0$.

The extension to general $C^*$-algebras follows from the same argument but was not formalized.

## References

- B. Recht, C. Ré, *Beneath the valley of the noncommutative arithmetic-geometric mean inequality: conjectures, case-studies, and consequences*, [arXiv:1202.4184](https://arxiv.org/abs/1202.4184).
- A. Israel, F. Krahmer, R. Ward, *An arithmetic-geometric mean inequality for products of three matrices*, Linear Algebra Appl. 488 (2016), 1–12, [doi:10.1016/j.laa.2015.09.013](https://doi.org/10.1016/j.laa.2015.09.013).
- T. Zhang, *A note on the matrix arithmetic-geometric mean inequality*, Electron. J. Linear Algebra 34 (2018), 283–287, [doi:10.13001/1081-3810.3555](https://doi.org/10.13001/1081-3810.3555).
- Z. Lai, L.-H. Lim, *Recht–Ré noncommutative arithmetic-geometric mean conjecture is false*, PMLR 119 (2020), 5608–5617, [arXiv:2006.01510](https://arxiv.org/abs/2006.01510).
- Y. Zhong, *When the noncommutative AM-GM inequality holds*, Frontiers in Applied Mathematics 2 (2026), 25–48, [doi:10.3934/fam.2026008](https://doi.org/10.3934/fam.2026008).
- J. Zhao, *A rank-one counterexample to a four-matrix operator-norm conjecture*, [arXiv:2612.13728](https://arxiv.org/abs/2612.13728).
