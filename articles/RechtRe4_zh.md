# 四个矩阵乘积的 Recht–Ré 非交换算术–几何平均不等式

## 一、结论

设 $A_1,\dots,A_n$ 是 $d\times d$ 复 Hermite 半正定矩阵,$\|\cdot\|$ 是算子范数。

**定理。** 对任意 $n\ge4$ 与任意 $d\ge1$,

$$
\Bigl\|\frac{1}{n(n-1)(n-2)(n-3)}\sum_{i,j,k,l\ \text{互不相同}}A_iA_jA_kA_l\Bigr\|\ \le\ \Bigl\|\Bigl(\frac1n\sum_{i=1}^nA_i\Bigr)^4\Bigr\| .
$$

实对称半正定矩阵是其特例。同一证明对任何含幺 $C^*$-代数中的正元也成立。

Recht 与 Ré 的猜想([arXiv:1202.4184](https://arxiv.org/abs/1202.4184))包含两个不等式,上式是其中第一个在乘积长度 $m=4$ 时的情形。第二个不等式在 $m=4$ 时是 8 次的,本文没有证明它。

## 二、问题背景

随机优化算法每一步都要抽取样本,抽样可以放回,也可以不放回。在最小二乘等问题中,比较两种方式的收敛速度会引出一个矩阵不等式:长度为 $m$、下标互不相同的乘积取平均,其范数是否不超过 $\bigl\|(\frac1n\sum A_i)^m\bigr\|$?

当 $A_i$ 都是非负实数时,这就是 Maclaurin 不等式。矩阵不可交换,标量情形的证明不再适用。

### 为什么 $m=4$ 是关键情形

| 乘积长度 | 已知情况 |
|---|---|
| $m=2,3$ | 对所有 $n\ge m$ 成立(Lai–Lim,[arXiv:2006.01510](https://arxiv.org/abs/2006.01510))。此前 Zhang 证明了 $m=3$ 且 $n$ 为 3 的倍数的情形([arXiv:1411.5058](https://arxiv.org/abs/1411.5058))。 |
| $m=4$,$n=4,5$ | Lai–Lim 的半定规划数值结果与不等式相符,但没有给出精确证书。 |
| $m=4$,$n=6$ | 本文引用的结果都没有覆盖。 |
| $m=4$,$n\ge7$ | 成立(Zhong,[arXiv:2610.04874](https://arxiv.org/abs/2610.04874))。 |
| $m=5$,$n=5$ | 不成立(Lai–Lim)。 |

所以 $m\le3$ 时不等式总成立,$m=5$ 时在 $n=5$ 处已经失败,$m=4$ 恰好夹在中间。Lai 与 Lim 在论文中提出了 $m=4$ 是否成立的问题,并猜测它对所有 $n\ge4$ 成立。

### 与 arXiv:2610.04874 的关系

Zhong 的主定理要求 $n\ge2\lceil m/2\rceil^2$,取 $m=4$ 得 $n\ge8$。同一篇论文还有另一个充分条件

$$n\sin^2\frac{\pi}{2m}\ge\Bigl\lceil\frac m2\Bigr\rceil-1 .$$

取 $m=4$,它化为 $n\ge4+2\sqrt2=6.82\ldots$,因此 $n=7$ 也已被覆盖,而 $n=6$ 没有。

本文的定理为 $n=4,5,6$ 给出了精确证明。对 $n\ge7$,不等式本身属于 Zhong,本文提供的是另一种证明。所有 $n\ge4$ 由同一个公式统一处理。

### 与 arXiv:2612.13728 的关系

Zhang 曾为 $m=n=4$ 提出一条路线:先证明更强的分块估计

$$\|A(BC+CB)D+D(BC+CB)A\|\le\frac1{64}\|A+B+C+D\|^4 ,$$

再把六个这样的块相加。Zhao 用四个秩一的 $2\times2$ 矩阵否定了这个估计,左边超出右边的倍数恰为 $1+\sqrt2$。

这说明分块估计的路线走不通,但并不否定 $m=4$ 的不等式本身。本文的证书同时处理所有乘积,利用了各块之间的抵消。

## 三、证明的三个步骤

### 第一步:化为两个算子不等式

记 $S_4$ 为对互异四元组求和的结果,并令

$$c_n=\frac{(n-1)(n-2)(n-3)}{n^3}.$$

只需证明:若 $\sum_iA_i\le I$,则 $-c_nI\le S_4\le c_nI$。

一般情形由缩放得到。令 $P=\sum_iA_i$,$\lambda=\|P\|$。

- 若 $\lambda=0$,则 $0\le A_i\le P=0$,所有 $A_i$ 为零,不等式两边都是 $0$。
- 若 $\lambda>0$,对 $A_i/\lambda$ 应用上述结论,得 $-c_n\lambda^4I\le S_4\le c_n\lambda^4I$。

把四元组倒序只是互异四元组之间的一个置换,所以 $S_4$ 是 Hermite 矩阵,从而 $\|S_4\|\le c_n\lambda^4=c_n\|P^4\|$。两边除以 $n(n-1)(n-2)(n-3)$ 即得定理。

### 第二步:一个对称的平方和恒等式

引入松弛变量 $A_0=I-\sum_{i\ge1}A_i\ge0$。对 $\varepsilon=1$(上界)和 $\varepsilon=-1$(下界),各有一个恒等式

$$
c_nI-\varepsilon S_4=\mathcal B_0+\frac1n\sum_{k=1}^n\mathcal B_k .
$$

其中 $\mathcal B_k$ 由形如 $X^*A_kY$ 的项组成,$X,Y$ 是次数不超过 2 的非交换多项式。

恒等式在 $A_1,\dots,A_n$ 的置换下不变,因此可以按对称群的表示把这些多项式分组。对 $k\ge1$,令 $x,y,z,w$ 取遍不等于 $k$ 的下标:

1. **不变和(平凡表示):** $I$、$\sum_xA_x$、$\sum_xA_kA_x$、$\sum_xA_xA_k$、$\sum_{x\ne y}A_xA_y$,系数是 $5\times5$ 对称矩阵 $t$。
2. **中心化的族(标准表示):** $A_x$、$A_kA_x$、$A_xA_k$、$\sum_{y\ne x}A_xA_y$、$\sum_{y\ne x}A_yA_x$,各自减去对 $x$ 的平均,系数是 $5\times5$ 对称矩阵 $s$。
3. **两行表示的项:** 对互异的 $x,y,z,w$ 取 $f=(A_x-A_z)(A_y-A_w)+(A_y-A_w)(A_x-A_z)$,只有一个权 $\rho_1$。

$k=0$ 时只需要长度为 0 和 2 的词,对应 $2\times2$ 矩阵 $g,h$ 与权 $\rho_0$。

不同表示之间没有交叉项,所以无论 $n$ 多大,矩阵的阶数都不超过 5,$n$ 只作为有理函数的变量出现在矩阵元中。例如上界证书中

$$
g=\begin{pmatrix}\dfrac{(n-1)(n-2)(n-3)}{n^3}&\dfrac{n^2-6n+11}{2n^2}\\[2mm]\dfrac{n^2-6n+11}{2n^2}&\dfrac{2n-7}{n}\end{pmatrix},\qquad
\rho_0=\frac{n-3}{2n(n-1)(n-2)},\qquad \rho_1=\frac1{2(n-2)} .
$$

两个证书的全部矩阵元列在论文中。

**$n=4$ 的情形。** 此时对 $k\ge1$,不等于 $k$ 的下标只有三个,取不出四个互异下标,因此第三组的和是空和。权 $\rho_1$ 在 $n=4$ 处仍是有限数,不会出现 $0/0$,也就不需要单独讨论。

**如何验证恒等式。** 用 $A_0=I-\sum A_k$ 把右边展开成词的线性组合。一个词的系数只取决于它的哪些字母相同,而且长度超过 5 的词不会出现。在字母换名和倒序的意义下,只有 30 种词型给出非平凡的条件,每个条件都是关于 $n$ 的两个有理函数相等。例如词型 $aba$ 给出

$$2n\,g_{01}=2t_{03}+t_{11}+\frac{s_{00}}{n-1}.$$

在上界证书中,两边同乘 $n(n-1)$ 后都等于 $n^3-7n^2+17n-11$。符号 $\varepsilon$ 只出现在词型 $abcd$ 的条件里。

### 第三步:用 $LDL^{\mathsf T}$ 分解证明正性

若实对称矩阵可以写成 $G=\sum_qD_q\ell_q\ell_q^{\mathsf T}$,其中 $D_q\ge0$,则

$$\sum_{i,j}G_{ij}X_i^*A_kX_j=\sum_qD_q\,Y_q^*A_kY_q\ge0,\qquad Y_q=\sum_i(\ell_q)_iX_i .$$

因此只需对 $g,h,t,s$ 作对称 Gauss 消元,并检查各主元的符号。令 $s=n-4\ge0$,每个主元都是 $s$ 的两个整系数多项式之商。除一个例外,这些多项式的系数全部非负,常数项为正,所以主元为正。

例外出现在下界证书的矩阵 $g$ 中。它的第二个主元的分子是

$$p(s)=175s^4+s\,(400s^2-1534s+2288)+911 .$$

配方一行即可解决:

$$1600\,(400s^2-1534s+2288)=(800s-1534)^2+1307644 .$$

于是 $s\ge0$ 时 $p(s)\ge911>0$。

另外有三个 $5\times5$ 矩阵是奇异的,它们的核向量可以明确写出,消元的最后一个主元恒为零。其中一个核来自等号成立的情形 $A_1=\dots=A_n$。至此证明完成。

## 四、Lean 4 形式化的结构

矩阵情形的定理已在 Lean 4(4.36.0 版)中基于 Mathlib 完成形式化证明。命题对所有 $n\ge4$、所有 $d\ge1$ 以及所有复 Hermite 半正定矩阵组陈述,范数是 $\mathbb C^d$ 上 Euclid 范数诱导的算子范数。证明只依赖三条标准公理:命题外延性、选择公理和商的可靠性。

形式化分为以下几层:

1. **命题。** 对四元集到 $n$ 元集的单射求和,系数取实数,因此不涉及自然数的截断减法或整除。
2. **证书。** 以精确有理函数的形式给出两组矩阵元。
3. **互异下标的求和公式。** 包括中心化、两行分量的投影,以及四个互异下标的容斥公式。
4. **代数恒等式。** 在任意实结合代数中,对符号变量 $n$ 证明,按词长 0 到 5 逐一比较系数。
5. **正性。** 令 $n=s+4$,把每个矩阵写成秩一矩阵的非负组合。
6. **收尾。** 由谱界得到范数估计,再作缩放,并处理 $\sum A_i=0$ 的情形。

第 4 层不涉及矩阵和范数,第 5 层不涉及非交换运算。两者分开之后,消元产生的大系数不会进入非交换计算。

一般 $C^*$-代数的版本可由同样的论证得到,但没有形式化。

## 五、尚未解决的问题

- Recht–Ré 的第二个不等式在 $m=4$ 时是否成立,本文没有给出结论。
- 下界中的常数 $c_n$ 不一定最优。Lai–Lim 的数值结果提示它可以改进。
- 对 $m=5$,不等式在 $n=5$ 时不成立,而由 Zhong 的定理,$n\ge18$ 时成立。中间的 $n$ 或许可以用更高次的对称证书来研究。

## 参考文献

- B. Recht, C. Ré, *Beneath the valley of the noncommutative arithmetic-geometric mean inequality: conjectures, case-studies, and consequences*, [arXiv:1202.4184](https://arxiv.org/abs/1202.4184).
- T. Zhang, *A note on the matrix arithmetic-geometric mean inequality*, Electron. J. Linear Algebra 34 (2018), 283–287, [doi:10.13001/1081-3810.3555](https://doi.org/10.13001/1081-3810.3555).
- Z. Lai, L.-H. Lim, *Recht–Ré noncommutative arithmetic-geometric mean conjecture is false*, PMLR 119 (2020), 5608–5617, [arXiv:2006.01510](https://arxiv.org/abs/2006.01510).
- Y. Zhong, *When the noncommutative AM-GM inequality holds*, Frontiers in Applied Mathematics 2 (2026), 25–48, [doi:10.3934/fam.2026008](https://doi.org/10.3934/fam.2026008).
- J. Zhao, *A rank-one counterexample to a four-matrix operator-norm conjecture*, [arXiv:2612.13728](https://arxiv.org/abs/2612.13728).
