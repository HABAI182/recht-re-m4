# Recht–Ré 非交换算术–几何平均不等式:至多八个矩阵乘积的精确阈值,以及两个矩阵乘积的对称化不等式

## 一、两个不等式

设 $A_1,\dots,A_n$ 是 $d\times d$ 复 Hermite 半正定矩阵,$\|\cdot\|$ 是由 Euclid 范数诱导的算子范数。对 $m\le n$,记

$$
W_{m,n}(A)=\frac{1}{n(n-1)\cdots(n-m+1)}\sum_{i_1,\dots,i_m\ \text{互不相同}}A_{i_1}A_{i_2}\cdots A_{i_m}.
$$

Recht 与 Ré 在 2012 年([arXiv:1202.4184](https://arxiv.org/abs/1202.4184))提出了两个猜想。

**第一不等式**

$$
\|W_{m,n}(A)\|\le\Bigl\|\frac1n\sum_{i=1}^nA_i\Bigr\|^m .\tag{1}
$$

**对称化不等式**

$$
\Bigl\|\operatorname*{平均}_{\text{互不相同}}A_{i_k}\cdots A_{i_1}A_{i_1}\cdots A_{i_k}\Bigr\|\le\Bigl\|\operatorname*{平均}_{\text{全部 }(i_1,\dots,i_k)}A_{i_k}\cdots A_{i_1}A_{i_1}\cdots A_{i_k}\Bigr\| .\tag{2}
$$

两者一般都不成立。本文讨论它们在哪些 $(m,n)$、$(k,n)$ 处成立,并要求结论对所有维数 $d$ 有效。

矩阵 $W_{m,n}(A)$ 是 Hermite 的。由齐次性,(1) 等价于:当 $A_i\succeq0$ 且 $\sum A_i\preceq nI$ 时

$$
-I\preceq W_{m,n}(A)\preceq I .\tag{3}
$$

记 $n_0^-(m)$ 为最小的 $N\ge m$,使得对所有 $n\ge N$ 与所有 $d$,(3) 的下界成立;$n_0^+(m)$ 对上界同样定义;$n_0(m)=\max\{n_0^-(m),n_0^+(m)\}$。

## 二、第一不等式的阈值

| $m$ | $n_0^-(m)$ | $n_0^+(m)$ | $n_0(m)$ | 下界失败的 $n$ | 上界失败的 $n$ | 验证方式 |
|---|---|---|---|---|---|---|
| 1, 2, 3 | $m$ | $m$ | $m$ | 无 | 无 | 已知结果 |
| 4 | 4 | 4 | 4 | 无 | 无 | Lean 4 |
| 5 | 6 | 5 | 6 | 5 | 无 | Lean 4;$n_0^+(5)=5$ 为精确有理数验证 |
| 6 | 8 | 7 | 8 | 6, 7 | 6 | Lean 4 |
| 7 | 11 | 9 | 11 | 7 至 10 | 7, 8 | Lean 4 |
| 8 | 14 | 11 | 14 | 8 至 13 | 8, 9, 10 | 精确有理数验证,未形式化 |

“失败”指在某个维数 $d$ 上失败,此时在更大的维数上也失败。对固定的小维数,阈值可能更小,这里不作断言。

两种验证方式的含义不同:

- **Lean 4**:定理及其证明由 Lean 4 的内核检查,所用范数是 Mathlib 中的算子范数,只依赖三条标准公理 `propext`、`Classical.choice`、`Quot.sound`。
- **精确有理数验证**:证书由两个分别编写的程序在有理数算术下检查,没有浮点运算,但也没有经过证明助手检查。

### 证明思路

成立的部分来自平方和证书。令 $A_0=nI-\sum A_i\succeq0$,把 $I\mp W_{m,n}(A)$ 写成

$$
\sum_{k=0}^{n}\sum_t f_{k,t}^*\,A_k\,f_{k,t}
$$

的形式,其中 $f_{k,t}$ 是 $A_1,\dots,A_n$ 的非交换多项式。利用 $S_n$ 对称性,这个恒等式化为有限条关于 $n$ 的恒等式,正性化为有限个系数是 $n$ 的多项式的小矩阵的半正定性。因此一份证书同时覆盖一个阈值以上的全部 $n$,不需要另外引用大 $n$ 的一般定理。

$m=8$ 时,证书只使用长度不超过 4 且没有重复字母的单词。它有 1795 个独立系数、24 个对称块。恒等式在全部 26443 种长度不超过 9 的字母重合模式上逐一验证,残差为零。

### 下界的反例

记 $\mathbf 1=(1,\dots,1)^{T}$,$z_j=e_j-\frac1n\mathbf 1$,$\Pi=I-\frac1n\mathbf 1\mathbf 1^{T}$。取

$$
A_j=I-\beta\Pi+\beta n\,z_jz_j^{T}+\kappa(\mathbf 1z_j^{T}+z_j\mathbf 1^{T}).
$$

则 $\sum A_j=nI$;当 $-\frac1{n-2}\le\beta\le1$ 且 $(n-1)\kappa^2\le1+\beta(n-2)$ 时 $A_j\succeq0$。并且 $W_{m,n}(A)\mathbf 1=c_m\mathbf 1$,其中

$$
c_0=c_1=1,\qquad c_{j+2}=(2-2\beta)c_{j+1}-(1-2\beta+\kappa^2)c_j .
$$

只要 $c_m<-1$,下界就失败。例如 $(m,n)=(6,7)$ 时取 $\beta=0,\kappa=\frac25$,得 $c_6=-\frac{15939}{15625}$;$(8,11)$ 时取 $\beta=\frac1{40},\kappa=\frac7{20}$,得 $c_8=-\frac{30391674417}{25600000000}$。这个矩阵族在 $\kappa$ 取最大值时由 Zhong([arXiv:2610.04874](https://arxiv.org/abs/2610.04874))引入,它给出的渐近常数 $2/\pi^2$ 也属于 Zhong。

$m=n=5$ 时有一个二阶反例:

$$
A_1=\begin{pmatrix}2&0\\0&0\end{pmatrix},\quad A_2=\begin{pmatrix}0&0\\0&2\end{pmatrix},\quad A_3=\tfrac{24}{25}\begin{pmatrix}1&1\\1&1\end{pmatrix},\quad A_4=\tfrac1{50}\begin{pmatrix}51&-24-45i\\-24+45i&51\end{pmatrix},\quad A_5=\overline{A_4}.
$$

五个矩阵的和是 $5I$,而 $W_{5,5}(A)$ 在向量 $(1,-1)^{T}$ 上的特征值是 $-\frac{78624}{78125}$,小于 $-1$。

## 三、一般 $m$ 的上界

在上面的矩阵族中加入 $S_n$ 的不可约表示 $S^{(n-2,2)}$,得到维数为 $\frac{n(n-1)}2$ 的新矩阵族。

**定理。** 设 $m\ge7$ 且 $m\le n<\dfrac{3}{1-\cos(2\pi/m)}$,则 (3) 的上界在每个 $d\ge\frac{n(n-1)}2$ 上失败。因此

$$
n_0^+(m)\ \ge\ \Bigl\lceil\frac{3}{1-\cos(2\pi/m)}\Bigr\rceil\ >\ \frac{3m^2}{2\pi^2}\qquad(m\ge7).
$$

部分精确值:$(m,n)=(7,8)$ 时特征值为 $\frac{122432}{109375}$,$(8,9)$ 时为 $\frac{222973}{156250}$,$(8,10)$ 时为 $\frac{30926416}{26796875}$,都大于 1。这个界在 $m=8$ 时是精确的,在 $m=7$ 时不是。

## 四、对称化不等式

### $k=7$ 与 $k=8$

(2) 在 $(k,n)=(7,7),(8,8),(8,9)$ 处有有理数反例,左右两边之比约为 $1.008370$、$1.085653$、$1.003182$。其中 $(7,7)$ 的反例已在 Lean 4 中形式化,另外两个是精确有理数验证。

### $k=2$

| $n$ | (2) 在 $k=2$ 时 | 依据 |
|---|---|---|
| 2 | 成立 | Recht 与 Ré |
| 3 至 37 | 成立 | 每个 $n$ 一份精确有理数证书;$n\ge29$ 时还用到下面的引理 |
| 38 至 49 | 未知 | |
| 50, 51 | 不成立 | 50 维的有理数反例,精确验证 |
| $\ge52$ | 不成立 | 一个显式矩阵族,已在 Lean 4 中形式化 |

记 $P=\sum_aB_a^2$,$T=\sum_bB_bPB_b$,$V=\sum_{a\ne b}B_bB_a^2B_b$。$k=2$ 的不等式就是 $\lambda_{\max}(V)\le(1-\frac1n)\lambda_{\max}(T)$。

**引理。** $\lambda_{\max}(P)^2\le\dfrac{\sqrt n+1}2\,\lambda_{\max}(T)$,并且常数对每个 $n$ 都是最优的。

**定理。** 设 $\rho_n$ 是 $\lambda_{\max}(V)/\lambda_{\max}(T)$ 的上确界,则

$$
\frac{2}{n(\sqrt n+1)}\le1-\rho_n\ (n\ge1),\qquad 1-\rho_n\le516\,n^{-3/2}\ (n\ge8).
$$

所以 $1-\rho_n$ 的真实阶是 $n^{-3/2}$,而 (2) 要求它至少是 $\frac1n$。这解释了为什么 $n$ 大时不等式必然失败。另一方面 $\rho_n\le1$,所以 (2) 的左边至多是右边的 $\frac n{n-1}$ 倍。$n\ge52$ 的反例超出的量很小,在 $n=52$ 处约为 $5.8\times10^{-10}$。

秩一矩阵也有反例,例如 $n=2056$,$d=257$。

## 五、与已有工作的关系

以下按 2026 年 12 月 22 日的公开资料整理。检索以关键词方式进行,覆盖 arXiv、Zenodo、GitHub 和 AIRR.SCIENCE,不是穷尽的文献调查。除特别说明外,我们没有审核下列软件仓库与存档记录。其中 AIRR 条目是该存档标明“尚未筛选、未经同行评审”的工作论文,这里只转述其中的主张。

- **$m\le3$**:Recht 与 Ré;Israel、Krahmer 与 Ward(2016,[arXiv:1411.0333](https://arxiv.org/abs/1411.0333),三个矩阵的一个相关不等式);Zhang(2018,[doi:10.13001/1081-3810.3555](https://doi.org/10.13001/1081-3810.3555));Lai 与 Lim(2020,[arXiv:2006.01510](https://arxiv.org/abs/2006.01510))。
- **反例的起点**:Lai 与 Lim 证明 (1) 在 $m=n=5$ 处失败。De Sa(NeurIPS 2020)给出两个不等式的结构化反例,其中 (2) 的反例在 $k=n=10$。
- **一般的成立范围**:Zhong(*Frontiers in Applied Mathematics* 2 (2026), 25–48, [doi:10.3934/fam.2026008](https://doi.org/10.3934/fam.2026008),[arXiv:2610.04874](https://arxiv.org/abs/2610.04874))的定理 1.1 在 $n\ge4m^2$ 时给出下界,定理 1.2 在 $n\ge2\lceil m/2\rceil^2$ 时给出 (1),定理 3.5 给出更细的条件。这些结果已由 Zhong 的[仓库](https://github.com/lowrank/noncommutative-amgm-lean)(2026 年 11 月 17 日)在 Lean 中对实矩阵、以算子序的形式给出形式化。Eriksson 的工作论文 [ARR-2026-00KMYD0W1K9MWAVD](https://airr.science/papers/ARR-2026-00KMYD0W1K9MWAVD/)(2026 年 12 月 8 日)宣布了更大的范围 $n\ge\csc^2(\pi/(2m))$,对 $m=8$ 即 $n\ge27$。
- **$m=4,5$ 的完整范围**:一份匿名存档([doi:10.5281/zenodo.21709239](https://doi.org/10.5281/zenodo.21709239),2026 年 7 月)与 Eriksson([记录](https://airr.science/papers/ARR-2026-5YG0TT1H3V9EP97Z/))都已宣布;$m=4$ 另有 [de Vries 的仓库](https://github.com/Horizonfocus/recht-re-m4)。Jones 的[仓库](https://github.com/JD-Jones-ASES/rr-exact)给出并形式化了 $m=n=5$ 的二阶反例。
- **$m=6,7$ 的双侧阈值与一般下界**:Eriksson 的工作论文 [ARR-2026-361KBXV4HJ99VSD5](https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/)(署期 2026 年 12 月 8 日,12 月 9 日存档,[仓库](https://github.com/lluiseriksson/recht-re-degree-6-7-upper-refutation))先于本文宣布了 $n_0^-(6)=8$、$n_0^-(7)=11$(在 $(7,10)$ 处给出值 $-\frac{1859375}{1769472}$)、$n_0^-(8)\ge14$,上界在 $m=6,n\ge7$ 与 $m=7,n\ge9$ 时成立,以及对所有 $m\ge5$ 的 $n_0^-(m)\ge\bigl\lceil\frac1{1-\cos(\pi/m)}\bigr\rceil$。两者方法不同:该文用 65 份逐个 $n$ 的证书,由 Python 程序检查,更大的 $n$ 引用 Zhong 的定理;本文的证书对 $n$ 一致,不使用 Zhong 的定理。
- **上界的失败**:用单位矩阵填充得到 $n=m\ge6$ 时上界失败,以及 $(7,7)$ 处的值 $\frac{437}{360}$,属于 Eriksson 的[另一仓库](https://github.com/lluiseriksson/recht-re-upper-threshold-m6-bargmann-galois-fourier)。$m\ge20$、$n<\frac12\csc^2(\pi/m)$ 时上界失败属于上一条的工作论文。
- **相关但不同的命题**:Liu([arXiv:2611.07649](https://arxiv.org/abs/2611.07649))研究先取范数再取平均的不等式。Zhao([arXiv:2612.13728](https://arxiv.org/abs/2612.13728))否定了 Zhang 为 $m=4$ 提出的一个充分条件,这不影响 $m=4$ 时 (1) 的成立。
- **算子序形式**:Albar、Junge 与 Zhao([arXiv:1803.02435](https://arxiv.org/abs/1803.02435))证明 (2) 的算子序加强在 $k=3$、$n\ge3$ 时不成立,并研究了另一个相关的不等式,其右边是均值的幂 $\|\frac1n\sum A_i^*A_i\|^k$。
- **(2) 的形式化陈述**:Lean4Human 的[仓库](https://github.com/lean4human/L4H-20261211-202305-0BBF-RechtReQuadraticMatrixProductMean)(2026 年 12 月 11 日)把 (2) 作为未决问题发布了 Lean 陈述,没有附证明或否证。De Sa 在 $k=n=10$ 的反例已经说明该陈述不成立。

因此,本文对 $m\le7$ 的双侧阈值不主张首创。这里给出的是另一套对 $n$ 一致的证明,以及对复矩阵和 Mathlib 算子范数的 Lean 4 形式化。据我们所知,截至 2026 年 12 月 22 日,下列结论没有见于其他公开资料:

- $(m,n)=(7,8)$ 处上界失败,从而 $n_0^+(7)=9$(上述工作论文把这一点列为未解决;已在 Lean 4 中形式化);
- $m=8$ 的阈值 $n_0(8)=n_0^-(8)=14$ 与 $n_0^+(8)=11$,包括上界在 $(8,9)$、$(8,10)$ 处失败,以及对 $n\ge14$(下界)和 $n\ge11$(上界)一致的证书。这对该工作论文提出的问题“$n_0(8)$ 是否等于 14”给出肯定回答;
- 第三节关于一般 $m$ 上界的定理。它把该工作论文中的界 $\frac12\csc^2(\pi/m)$ 提高到 3 倍,从 $m=8$ 起优于此前的界,并对其中的第 4 个未解决问题给出否定回答;
- (2) 在 $(7,7),(8,8),(8,9)$ 处的反例;
- (2) 在 $k=2$ 时的上述结论:$n\ge50$ 时不成立,$3\le n\le37$ 时的证书,阶 $n^{-3/2}$,以及最优常数 $\frac{\sqrt n+1}2$。

## 六、尚未解决的问题

- $n_0(m)/m^2$ 的极限是否存在,值是多少?已知下极限不小于 $2/\pi^2$,上极限不大于 $1/2$(Zhong);Eriksson 宣布的结果会把后者改进为 $4/\pi^2$。
- $n_0(9)$ 是多少?已知 $18\le n_0(9)\le50$。
- 是否对所有 $m$ 都有 $n_0^+(m)\le n_0^-(m)$?
- $k=2$ 且 $38\le n\le49$ 时 (2) 是否成立?
- $k=3,4,5,6$ 时 (2) 最早在哪个 $n$ 处失败?
