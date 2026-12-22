COMPLETED / TASK_COMPLETED

Clean 10-minute harvest sweep completed on `https://claude.ai` (single tab, returned cleanly to `https://claude.ai/duet`). Channel 15 (`unified-paper-m4-to-m7-draft`, `https://claude.ai/duet/chan_01VjJwchchyUUK8cssEPsM3M`) has **COMPLETED** (no Artifact links created; full LaTeX manuscript delivered across 5 parts + `recht-re.bib` + author notes). Exact usage figures and the complete verbatim text of ALL Claude messages are below.

---

### 1. Usage Summary (`https://claude.ai/settings/usage` -> `https://claude.ai/new#settings/usage`, `Last updated: just now`)
- **Claude Duet 24-hour limit:** `$53.82 / $75 USD used` (`Resets at 6:55 PM`)
- **Claude Duet credit (weekly):** `$53.82 / $500 USD used` (`Resets Sat 10:00 AM`)
- **Pro Current session (5h):** `100%` (`Now: 3 hr 32 min of 5 hr`, `2x`, `Resets at 1:30 AM`)
- **Pro This week:** `39%` (`Now: day 3 of 7`, `Resets Saturday 10:00 AM`)

---

### 2. Channel 15 (`unified-paper-m4-to-m7-draft`) — Complete Verbatim Claude Messages

#### Intro & Priority Notes
I'm checking the citations and re-deriving the key exact values first, then I'll post the full LaTeX here in parts.

The key exact values I could recompute all check out. I also found a priority problem with the identity-padding result, so I'm confirming that before I write the credit table. The LaTeX comes next.

The full manuscript follows: five LaTeX parts to paste in order into main.tex, then recht-re.bib. Three of your new claims are already public, so I credited them differently from your brief.

**Priority changes I made**

Lluis Eriksson's m = 6 upper-threshold repo already states these:
- Identity padding: appending A = I to the octahedron makes the upper bound fail at n = m for every m ≥ 6. The repo calls this a "one-line corollary".
- The 437/360 witness at (7,7): it's in the repo's table, along with diagonal witnesses for m = 8 to 20.
- m = 7 upper bound for n ≥ 9: the repo says prior work proved it, but gives no source.

I found no earlier claim for these, so the paper presents them as new "to our knowledge":
- the lower-side thresholds 8 (m = 6) and 11 (m = 7)
- the upper-side failure at (7,8)
- the mφ = ℓπ refinement of Zhong's family
- the symmetrized results

Zhong also writes that the optimal constant is "likely 4/π²", not 2/π². Section 9 therefore leaves the constant open.

**What you need to fill in (each is marked `\fillin{...}`)**
- the author details, repository URL, commit and DOI
- the 9×9 matrices for (7,8)
- the (g, q) parameters for (8,8) and (8,9)
- the AI-use statement, which I drafted for you to edit

**What I checked by hand**
- Lower-side witnesses: every rational value for m = 5, 6 and 7 matches the recurrence.
- (7,7) symmetrized example: I get 0.972614 against 0.964541, which matches yours.
- (5,5) witness: I didn't have your 2×2 matrices, so I derived a new one with a full proof. Its eigenvalue is −78624/78125. Please run it through your checker, or swap in your Lean one.

**What I didn't check**
- the sum-of-squares certificates, the Lean builds, and the (7,8), (8,8) and (8,9) numbers, which are stated as you gave them
- whether the LaTeX compiles
- Eriksson's other repos, because GitHub fetches hit a limit on my side

Sources: Eriksson m = 6 repo, Zhong, Liu, Zhao, Lai–Lim

---

#### Part 1 of 5: preamble, abstract, Section 1

```latex
\documentclass[11pt]{amsart}
\usepackage[T1]{fontenc}
\usepackage[utf8]{inputenc}
\usepackage[margin=1.05in]{geometry}
\usepackage{amsmath,amssymb,amsthm,mathtools}
\usepackage{booktabs,array,enumitem,microtype,xcolor}
\usepackage[colorlinks=true,linkcolor=blue,citecolor=blue,urlcolor=blue]{hyperref}

% ---------- items the author must supply ----------
\newcommand{\fillin}[1]{\textcolor{red}{\textbf{[#1]}}}
\newcommand{\repoURL}{\fillin{public repository URL}}
\newcommand{\repoCommit}{\fillin{commit hash}}
\newcommand{\dataDOI}{\fillin{archive DOI}}

% ---------- m = 7 Lean status: change \mSevenLeanfalse to \mSevenLeantrue ----------
\newif\ifmSevenLean
\mSevenLeanfalse
\DeclareRobustCommand{\mSevenLeanStatus}{%
  \ifmSevenLean checked by the Lean~4 kernel%
  \else verified in exact rational arithmetic, with the Lean~4 formalization in progress\fi}
\DeclareRobustCommand{\mSevenLeanShort}{\ifmSevenLean Lean\else exact $\mathbb{Q}$\fi}

% ---------- notation ----------
\newcommand{\R}{\mathbb{R}}
\newcommand{\C}{\mathbb{C}}
\newcommand{\Q}{\mathbb{Q}}
\newcommand{\Z}{\mathbb{Z}}
\newcommand{\one}{\mathbf{1}}
\newcommand{\norm}[1]{\left\lVert #1\right\rVert}
\newcommand{\ip}[2]{\langle #1,#2\rangle}
\newcommand{\ff}[2]{(#1)_{#2}}
\newcommand{\Ewo}{E_{\mathrm{wo}}}
\newcommand{\Ewr}{E_{\mathrm{wr}}}
\newcommand{\lmax}{\lambda_{\max}}
\newcommand{\lmin}{\lambda_{\min}}
\newcommand{\nlow}{n_0^{-}}
\newcommand{\nup}{n_0^{+}}
\DeclareMathOperator{\Tr}{Tr}
\DeclareMathOperator{\re}{Re}
\DeclareMathOperator{\spn}{span}

\theoremstyle{plain}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{corollary}[theorem]{Corollary}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\newtheorem{question}[theorem]{Question}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}

\title[Exact thresholds for the Recht--R\'e inequality]{Exact thresholds in the
Recht--R\'e noncommutative arithmetic--geometric mean inequality for products of
at most seven matrices}
\author{\fillin{author name}}
\address{\fillin{affiliation}}
\email{\fillin{email}}
\date{December 2026}
\subjclass[2020]{Primary 15A45, 47A63; Secondary 46L07, 68V20, 90C22}
\keywords{noncommutative arithmetic--geometric mean inequality, sampling without
replacement, noncommutative sums of squares, symmetry reduction, formal verification}

\begin{document}

\begin{abstract}
For positive semidefinite matrices $A_1,\dots,A_n$, Recht and R\'e conjectured that
the average of $A_{i_1}\cdots A_{i_m}$ over distinct indices has operator norm at most
$\lVert(\frac1n\sum_i A_i)^m\rVert$, and they stated a symmetrized analogue. Both
statements are known to be false in general. We determine where the first inequality
holds, in all matrix dimensions, for small $m$: for $m=4$ it holds for all $n\ge4$,
for $m=5$ exactly when $n\ge6$, for $m=6$ exactly when $n\ge8$, and for $m=7$ exactly
when $n\ge11$. For $m=6$ and $m=7$ the lower and upper operator bounds have different
thresholds, namely $8$ and $7$ for $m=6$, and $11$ and $9$ for $m=7$. The positive
results use $S_n$-symmetric noncommutative sum-of-squares certificates whose
coefficients are rational functions of $n$, one for each sign, and they do not rely on
any asymptotic theorem. A different choice of phase in a family of Zhong shows that the
threshold exceeds $2m^2/\pi^2$ for every $m\ge5$. For the symmetrized inequality we give
rational counterexamples with $(k,n)=(7,7)$, $(8,8)$ and $(8,9)$, and we prove the case
$k=2$ for $3\le n\le28$. The results for $m=4,5,6$ and the $(7,7)$ counterexample are
formalized in Lean~4 for the Euclidean operator norm of Mathlib; the result for $m=7$
is \mSevenLeanStatus.
\end{abstract}

\maketitle
\setcounter{tocdepth}{1}
\tableofcontents

%======================================================================
\section{Introduction}\label{sec:intro}
%======================================================================

\subsection{The two inequalities}
Let $A_1,\dots,A_n\in M_d(\C)$ be positive semidefinite and let $1\le m\le n$. Write
$\ff nm=n(n-1)\cdots(n-m+1)$ and
\begin{equation}\label{eq:W}
  W_{m,n}(A)=\frac1{\ff nm}\sum_{\substack{(i_1,\dots,i_m)\in[n]^m\\ \text{distinct}}}
  A_{i_1}A_{i_2}\cdots A_{i_m}.
\end{equation}
Motivated by the comparison of sampling with and without replacement in stochastic
gradient methods, Recht and R\'e \cite{RechtRe2012} conjectured that
\begin{equation}\label{eq:RR1}
  \norm{W_{m,n}(A)}\le\norm{\frac1n\sum_{i=1}^nA_i}^{m}
\end{equation}
and that
\begin{equation}\label{eq:RR2}
  \norm{\frac1{\ff nk}\sum_{\text{distinct}}
     A_{i_k}\cdots A_{i_1}A_{i_1}\cdots A_{i_k}}
  \le
  \norm{\frac1{n^k}\sum_{(i_1,\dots,i_k)\in[n]^k}
     A_{i_k}\cdots A_{i_1}A_{i_1}\cdots A_{i_k}} .
\end{equation}
We call \eqref{eq:RR1} the \emph{first inequality} and \eqref{eq:RR2} the
\emph{symmetrized inequality}. All norms are Euclidean operator norms.

Both are false in general. Lai and Lim \cite{LaiLim2020} disproved \eqref{eq:RR1} at
$m=n=5$, and De Sa \cite{DeSa2020} gave structured counterexamples to both, including
$k=n=10$ for \eqref{eq:RR2}. In the other direction, \eqref{eq:RR1} is known for $m\le3$
and all $n\ge m$ \cite{RechtRe2012,Zhang2018,LaiLim2020}; see also Israel, Krahmer and
Ward \cite{IKW2016} for three matrices and a related inequality. Zhong \cite{Zhong2026}
proved \eqref{eq:RR1} whenever $n\ge2\lceil m/2\rceil^2$. This leaves finitely many open
values of $n$ for each fixed $m$, and we settle them for $m\le7$.

\subsection{Two-sided form and thresholds}
The matrix $W_{m,n}(A)$ is Hermitian, because reversing a product permutes the
summands. By homogeneity (Lemma~\ref{lem:reduction}), \eqref{eq:RR1} for all $A$ is
equivalent to
\begin{equation}\label{eq:twosided}
  -I\preceq W_{m,n}(A)\preceq I
  \qquad\text{whenever } A_i\succeq0,\ \ \sum_{i=1}^nA_i\preceq nI .
\end{equation}

\begin{definition}\label{def:thresholds}
Let $\nlow(m)$ be the least $N\ge m$ such that, for all $n\ge N$ and all $d\ge1$, the
lower bound $-I\preceq W_{m,n}(A)$ holds for every $A$ as in \eqref{eq:twosided}. Define
$\nup(m)$ in the same way with the upper bound $W_{m,n}(A)\preceq I$, and put
$n_0(m)=\max\{\nlow(m),\nup(m)\}$.
\end{definition}

\subsection{Results on the first inequality}

\begin{theorem}[$m=4$]\label{thm:m4}
Inequality \eqref{eq:RR1} holds for $m=4$, all $n\ge4$ and all $d\ge1$.
\end{theorem}

\begin{theorem}[$m=5$]\label{thm:m5}
Inequality \eqref{eq:RR1} holds for $m=5$, all $n\ge6$ and all $d\ge1$. For $m=n=5$ it
fails for every $d\ge2$.
\end{theorem}

\begin{theorem}[$m=6$]\label{thm:m6}
Let $m=6$.
\begin{enumerate}[label=\textup{(\alph*)}]
\item The lower bound in \eqref{eq:twosided}, and inequality \eqref{eq:RR1}, hold for
all $n\ge8$ and $d\ge1$. They fail for $n=6$ and every $d\ge2$, and for $n=7$ and every
$d\ge7$.
\item The upper bound in \eqref{eq:twosided} holds for all $n\ge7$ and $d\ge1$. It fails
for $n=6$ and every $d\ge3$.
\end{enumerate}
Hence $\nlow(6)=n_0(6)=8$ and $\nup(6)=7$.
\end{theorem}

\begin{theorem}[$m=7$]\label{thm:m7}
Let $m=7$.
\begin{enumerate}[label=\textup{(\alph*)}]
\item The lower bound in \eqref{eq:twosided}, and inequality \eqref{eq:RR1}, hold for
all $n\ge11$ and $d\ge1$. They fail for $n=7,8,9,10$ and every $d\ge n$.
\item The upper bound in \eqref{eq:twosided} holds for all $n\ge9$ and $d\ge1$. It fails
for $n=7$ and every $d\ge3$, and for $n=8$ and every $d\ge9$.
\end{enumerate}
Hence $\nlow(7)=n_0(7)=11$ and $\nup(7)=9$.
\end{theorem}

The positive parts of Theorems~\ref{thm:m4}--\ref{thm:m6} are checked by the Lean~4
kernel. The positive parts of Theorem~\ref{thm:m7} are \mSevenLeanStatus. All lower-side
counterexamples are proved by hand in the text.

\begin{theorem}[finite-$m$ bound]\label{thm:finite}
Let $\ell\in\{1,2\}$, $m>2\ell$ and $n\ge\max\{m,3\}$, and suppose that
\begin{equation}\label{eq:criterion}
  n<\frac1{1-\cos(\ell\pi/m)} .
\end{equation}
Then some real positive semidefinite $A_1,\dots,A_n\in M_n(\R)$ with $\sum_jA_j=nI$
satisfy $W_{m,n}(A)\one=(-1)^\ell\rho^m\,\one$, where
$\rho=\frac{n}{n-1}\cos\frac{\ell\pi}m>1$. Consequently
\begin{equation}\label{eq:nlow}
  \nlow(m)\ge\Big\lceil\frac1{1-\cos(\pi/m)}\Big\rceil>\frac{2m^2}{\pi^2}
  \qquad\text{for every } m\ge5 .
\end{equation}
\end{theorem}

The family of matrices in Theorem~\ref{thm:finite}, and the asymptotic constant
$2/\pi^2$, are due to Zhong \cite[\S1.1]{Zhong2026}. What we change is the phase
condition; see Section~\ref{sec:finite}.

\subsection{Results on the symmetrized inequality}

\begin{theorem}\label{thm:wv}
Inequality \eqref{eq:RR2} fails over $\R$, with rational positive semidefinite matrices,
for $(k,n)=(7,7)$ and every $d\ge7$, for $(8,8)$ and every $d\ge8$, and for $(8,9)$ and
every $d\ge9$.
\end{theorem}

\begin{theorem}\label{thm:k2}
Inequality \eqref{eq:RR2} holds for $k=2$, every $3\le n\le28$ and every $d\ge1$.
\end{theorem}

The $(7,7)$ case of Theorem~\ref{thm:wv} is checked by the Lean~4 kernel. The cases
$(8,8)$ and $(8,9)$, and Theorem~\ref{thm:k2}, are verified in exact rational arithmetic
and are not formalized. The case $k=n=2$ is due to Recht and R\'e \cite{RechtRe2012}.

\subsection{Phase diagram}
Table~\ref{tab:phase} collects what is known for $m\le8$.

\begin{table}[ht]
\centering\small
\caption{Thresholds for the first inequality. ``Lower'' and ``upper'' list the $n\ge m$
at which each bound in \eqref{eq:twosided} is known to fail in some dimension. The last
column is the range covered by \cite[Thm.~1.2]{Zhong2026}.}\label{tab:phase}
\begin{tabular}{@{}cccccll@{}}
\toprule
$m$ & $\nlow(m)$ & $\nup(m)$ & $n_0(m)$ & lower fails & upper fails & \cite{Zhong2026}\\
\midrule
$1$ & $1$ & $1$ & $1$ & none & none & $n\ge2$\\
$2$ & $2$ & $2$ & $2$ & none & none & $n\ge2$\\
$3$ & $3$ & $3$ & $3$ & none & none & $n\ge8$\\
$4$ & $4$ & $4$ & $4$ & none & none & $n\ge8$\\
$5$ & $6$ & $5$ or $6$ & $6$ & $5$ & none known & $n\ge18$\\
$6$ & $8$ & $7$ & $8$ & $6,7$ & $6$ & $n\ge18$\\
$7$ & $11$ & $9$ & $11$ & $7,8,9,10$ & $7,8$ & $n\ge32$\\
$8$ & $\in[14,32]$ & $\in[9,32]$ & $\in[14,32]$ & $8,\dots,13$ & $8$ & $n\ge32$\\
\bottomrule
\end{tabular}
\end{table}

For $m=5$ our certificates cover $n\ge6$. The repository \cite{ErikssonM45} also claims
the upper bound at $m=n=5$, which would give $\nup(5)=5$. The row $m=8$ combines
Theorem~\ref{thm:finite}, Lemma~\ref{lem:padding} and \cite{Zhong2026}.

\subsection{Relation to prior and concurrent work}\label{sec:credit}
Several results below were announced by others before or at about the same time as this
work. Table~\ref{tab:credit} records what we rely on, what overlaps, and what is new to
our knowledge. The literature search was last updated on December~22, 2026.

\begin{table}[ht]
\centering\footnotesize
\caption{Prior work, concurrent claims, and the contribution of this paper. We have not
audited the repositories \cite{ErikssonM45,ErikssonM6}.}\label{tab:credit}
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{0.15\textwidth}
                 >{\raggedright\arraybackslash}p{0.44\textwidth}
                 >{\raggedright\arraybackslash}p{0.33\textwidth}@{}}
\toprule
Statement & Prior or concurrent work & This paper\\
\midrule
$m\le3$ & Recht--R\'e \cite{RechtRe2012}, Israel--Krahmer--Ward \cite{IKW2016},
Zhang \cite{Zhang2018}, Lai--Lim \cite{LaiLim2020} & background\\
\addlinespace
$m=4$ & Zhong: $n\ge7$ by \cite[Thm.~3.5]{Zhong2026} and $n\ge8$ by
\cite[Thm.~1.2]{Zhong2026}. Eriksson \cite{ErikssonM45,ErikssonAIRR}: all $n\ge4$
claimed, with positivity checks in core Lean &
independent proof with one certificate per sign; formalization for Mathlib's operator
norm\\
\addlinespace
$m=5$ & Lai--Lim: failure at $n=5$. Zhong: $n\ge18$. Eriksson
\cite{ErikssonM45,ErikssonAIRR}: valid iff $n\ge6$ claimed &
independent proof; a $2\times2$ witness at $n=5$; formalization as above\\
\addlinespace
$m=6$, upper & Zhong: $n\ge18$. Eriksson \cite{ErikssonM6}: failure at $n=6$ with value
$\frac{81}{80}$, and validity for $n\ge7$ credited there to a companion paper &
independent proof for $n\ge7$; formalization as above\\
\addlinespace
$m=6$, lower & Zhong: $n\ge18$ & failure at $n=7$ and validity for $n\ge8$, new to our
knowledge\\
\addlinespace
$m=7$, upper & Zhong: $n\ge32$. The repository \cite{ErikssonM6} lists the witness
$\frac{437}{360}$ at $n=7$ and states, without a source, that validity for $n\ge9$ was
proved earlier & certificate for $n\ge9$; failure at $n=8$, new to our knowledge\\
\addlinespace
$m=7$, lower & Zhong: $n\ge32$, and failures from \cite[\S1.1]{Zhong2026} and
\cite{DeSa2020} & failure at $n=10$ and validity for $n\ge11$, new to our knowledge\\
\addlinespace
upper bound at $n=m\ge6$ & Eriksson \cite{ErikssonM6}: identity padding, and further
diagonal witnesses for $m\le20$ & proof included for completeness\\
\addlinespace
large $m$ & De Sa \cite{DeSa2020}; Zhong \cite[\S1.1]{Zhong2026}: equivariant family and
constant $2/\pi^2$ & sharper phase condition, giving \eqref{eq:nlow} for all $m\ge5$\\
\addlinespace
symmetrized & Recht--R\'e: $k=n=2$. De Sa \cite{DeSa2020}: failure at $(10,10)$ &
failures at $(7,7)$, $(8,8)$, $(8,9)$; validity for $k=2$, $3\le n\le28$\\
\bottomrule
\end{tabular}
\end{table}

Two further papers concern related but different statements. Liu \cite{Liu2026} studies the
\emph{expected-norm} inequality, in which the norm is taken before averaging. The
counterexamples with six factors in \cite{Liu2026} therefore do not contradict
Theorem~\ref{thm:m6}. Zhao \cite{Zhao2026} disproves a four-matrix operator-norm estimate
that Zhang had proposed as a sufficient condition for $m=4$. This closes one route to
Theorem~\ref{thm:m4} without affecting its truth.

The Lean code in \cite{ErikssonM45} is described there as core Lean without Mathlib, and it
checks positivity of integer polynomials that occur in the certificates. The code in
\cite{ErikssonM6} is likewise described as independent of Mathlib. Our formal statements
are instead about complex matrices, positive semidefiniteness and the operator norm as
defined in Mathlib; see Section~\ref{sec:lean}.
```

---

#### Part 2 of 5: Sections 2 and 3

```latex
%======================================================================
\section{Setup, homogenization and the operator norm}\label{sec:setup}
%======================================================================

\subsection{Reduction to the slice}

\begin{lemma}\label{lem:reduction}
Fix $m\le n$ and $d$. Inequality \eqref{eq:RR1} holds for all positive semidefinite
$A_1,\dots,A_n\in M_d(\C)$ if and only if \eqref{eq:twosided} holds in dimension $d$.
Each bound in \eqref{eq:twosided} is equivalent to its homogeneous form: the lower one to
$W_{m,n}(A)\succeq-\norm{B}^mI$ and the upper one to $W_{m,n}(A)\preceq\norm{B}^mI$ for
all positive semidefinite $A$, where $B=\frac1n\sum_iA_i$.
\end{lemma}

\begin{proof}
Reversing the order of the factors permutes the summands of \eqref{eq:W}, so
$W=W_{m,n}(A)$ is Hermitian. For Hermitian $W$ and $c\ge0$ we have $\norm W\le c$ if and
only if $-cI\preceq W\preceq cI$.

Assume \eqref{eq:twosided} and let $A_i\succeq0$. If $B=0$ then
$0\preceq A_i\preceq\sum_jA_j=0$, since the other summands are positive semidefinite, so
every $A_i=0$ and there is nothing to prove. If $b=\norm B>0$, then $A_i'=A_i/b$ satisfies
$\sum_iA_i'\preceq nI$. Since $W_{m,n}(A)=b^mW_{m,n}(A')$, the bounds for $A'$ give the
homogeneous bounds for $A$. Conversely, if $\sum_iA_i\preceq nI$ then $\norm B\le1$, and
the homogeneous bounds imply \eqref{eq:twosided}.
\end{proof}

\begin{remark}[dimension]\label{rem:dim}
If a bound in \eqref{eq:twosided} fails in dimension $d$, it fails in every dimension
$d'\ge d$: replace $A_i$ by $A_i\oplus0$. In the examples below we always have
$\sum_iA_i=nI_d$, so $\norm{\frac1n\sum_iA_i\oplus0}=1$ and \eqref{eq:RR1} itself fails.
\end{remark}

\begin{remark}[operator algebras]\label{rem:cstar}
The positive results rest on algebraic identities with positive coefficients
(Section~\ref{sec:framework}). They hold verbatim for positive elements of any unital
$C^*$-algebra. The formalization covers complex matrices only.
\end{remark}

\subsection{The slack variable}
Under the constraint in \eqref{eq:twosided}, put
\begin{equation}\label{eq:slack}
  A_0=nI-\sum_{i=1}^nA_i\succeq0,\qquad\text{so that}\qquad \sum_{k=0}^nA_k=nI .
\end{equation}

\begin{lemma}\label{lem:bare}
For every noncommutative polynomial $f$ in $A_1,\dots,A_n$ we have
$f^*f=\frac1n\sum_{k=0}^nf^*A_kf$.
\end{lemma}
\begin{proof}
Insert \eqref{eq:slack} between $f^*$ and $f$.
\end{proof}

Thus unweighted squares are never needed once the weighted squares $f^*A_kf$ with the same
$f$ are allowed.

\subsection{The norm in the formalization}\label{sec:l2}
Mathlib equips $M_d(\C)$ with several norms, selected by opening a namespace. We use
\texttt{Matrix.Norms.L2Operator}, the norm induced by the Euclidean norm on $\C^d$, which
is the norm in \eqref{eq:RR1}. A sum-of-squares certificate is an algebraic identity and
says nothing about a norm by itself. It is converted into a norm bound only through the
equivalence used in the proof of Lemma~\ref{lem:reduction}, namely that
\begin{equation}\label{eq:bridge}
  H=H^*,\quad -cI\preceq H\preceq cI\quad\Longleftrightarrow\quad H=H^*,\quad\norm H\le c ,
\end{equation}
and this equivalence is proved in Lean as a separate lemma.

%======================================================================
\section{Uniform symmetric certificates}\label{sec:framework}
%======================================================================

\subsection{Form of a certificate}
A \emph{word} $\omega=(\omega_1,\dots,\omega_r)$ has letters in $[n]$. We write
$A_\omega=A_{\omega_1}\cdots A_{\omega_r}$ and $A_\emptyset=I$, so
$A_\omega^*=A_{\omega_r}\cdots A_{\omega_1}$. Let $\Omega_r$ be the set of words of length
at most $r$.

\begin{definition}\label{def:cert}
Let $\varepsilon\in\{+,-\}$. A \emph{certificate of order $r$} for the sign $\varepsilon$
consists of real symmetric kernels $K_0$ on $\Omega_r$ and $K_1^{(k)}$ on $\Omega_r$ for
$k\in[n]$ such that, for all matrices $A_1,\dots,A_n$ and with $A_0$ as in
\eqref{eq:slack},
\begin{equation}\label{eq:cert}
  I-\varepsilon W_{m,n}(A)=\sum_{\upsilon,\omega\in\Omega_r}K_0(\upsilon,\omega)\,
     A_\upsilon^*A_0A_\omega
   +\sum_{k=1}^n\sum_{\upsilon,\omega\in\Omega_r}K_1^{(k)}(\upsilon,\omega)\,
     A_\upsilon^*A_kA_\omega ,
\end{equation}
and all kernels are positive semidefinite.
\end{definition}

If a certificate exists, then $I-\varepsilon W_{m,n}(A)\succeq0$ whenever
$A_0,\dots,A_n\succeq0$. Indeed, factoring $K=\sum_t\xi_t\xi_t^{T}$ turns every sum in
\eqref{eq:cert} into $\sum_tf_t^*A_kf_t$ with $f_t=\sum_\omega\xi_t(\omega)A_\omega$. The
sign $\varepsilon=+$ gives the upper bound and $\varepsilon=-$ the lower bound. The
right-hand side has degree at most $2r+1$. We use $r=2$ for $m=4,5$ and $r=3$ for $m=6,7$.

\begin{remark}[no gain from squares of the next degree]\label{rem:L8}
Let $m\le2r+1$. Adding unweighted squares $f^*f$ with $\deg f=r+1$ to \eqref{eq:cert} does
not enlarge the set of provable bounds. The only terms of degree $2r+2$ would be
$\sum_tg_t^*g_t$, with $g_t$ the leading part of $f_t$. In the free algebra a word of even
length splits uniquely into two halves of equal length, so the coefficient of
$A_\omega^*A_\omega$ in $\sum_tg_t^*g_t$ is $\sum_t|g_t(\omega)|^2$. The left side of
\eqref{eq:cert} has no such term, so every $g_t$ vanishes. The next useful order is
therefore $r+1$ with weighted squares.
\end{remark}

\subsection{Symmetry reduction and patterns}
The left side of \eqref{eq:cert} is invariant under simultaneous relabeling of
$A_1,\dots,A_n$ by $S_n$ and under reversal of words. Averaging over $S_n$, we may assume
that $K_0(\upsilon,\omega)$ depends only on the joint coincidence pattern of
$(\upsilon,\omega)$, and that $K_1^{(k)}(\upsilon,\omega)$ depends only on the joint
pattern of $(\upsilon,k,\omega)$. A \emph{pattern} of length $\ell$ is a set partition of
$\{1,\dots,\ell\}$, recorded by its restricted growth string. For a pattern $\pi$ with $b$
blocks put
\[
  O_\pi(A)=\sum_{\omega\in[n]^\ell\,:\,\omega\text{ has pattern }\pi}A_\omega ,
\]
a sum of $\ff nb$ words. In particular $W_{m,n}=O_{12\cdots m}/\ff nm$.

Grouping the words in \eqref{eq:cert} by pattern reduces it to one scalar equation for each
pattern of length at most $2r+1$. After multiplication by a common denominator, these are
identities between polynomials in $n$ with integer coefficients. For $r=3$ the number of
patterns is
\begin{equation}\label{eq:bell}
  \sum_{\ell=0}^{7}\mathrm{Bell}(\ell)=1+1+2+5+15+52+203+877=1156 .
\end{equation}
Checking \eqref{eq:cert} for all $n$ at once is thus a finite computation in $\Z[n]$, and no
sum over $[n]^{\ell}$ is ever expanded.

\subsection{Isotypic blocks}\label{sec:blocks}
Positivity of the kernels is decided on isotypic components. For a partition
$\lambda=(n-c,\mu)$ of $n$ with $|\mu|=c$, let $S^\lambda$ be the corresponding irreducible
representation of $S_n$; the \emph{$(n-2,2)$ block}, for example, is the block attached to
the Young diagram with rows of length $n-2$ and $2$. Words with a fixed pattern on $b$
letters span the permutation module on injective $b$-tuples. Counting multiplicities gives
Table~\ref{tab:blocks} for $r=3$. The kernels $K_1^{(k)}$ are invariant only under the
stabilizer $S_{n-1}$ of $k$.

\begin{table}[ht]
\centering\small
\caption{Sizes of the isotypic blocks for certificates of order $3$, for $n\ge7$. The
total number of Gram entries is $211+797=1008$.}\label{tab:blocks}
\begin{tabular}{@{}lccccccc@{}}
\toprule
$\mu$ & $\emptyset$ & $(1)$ & $(2)$ & $(1,1)$ & $(3)$ & $(2,1)$ & $(1,1,1)$\\
\midrule
$K_0$, under $S_n$ & $9$ & $14$ & $7$ & $7$ & $1$ & $2$ & $1$\\
$K_1^{(k)}$, under $S_{n-1}$ & $23$ & $28$ & $10$ & $10$ & $1$ & $2$ & $1$\\
\bottomrule
\end{tabular}
\end{table}

The program for $m=6$ and the program for $m=7$ have the same blocks and the same
constraints. They differ only in the target, which is the single pattern $123456$ or
$1234567$.

\subsection{From blocks to kernels without representation theory}\label{sec:frame}
The table above explains how the certificates were found. The verification does not use it.
Instead, positivity of a kernel is certified by an explicit \emph{frame identity}. For each
$\mu$ with $|\mu|=c$ we fix integer-valued functions $\varphi_{\mu,a}(p,\omega)$, where $p$
runs over injective $2c$-tuples in $[n]$ and $a$ indexes the rows of the block. We then
verify
\begin{equation}\label{eq:frame}
  D(n)\,K(\upsilon,\omega)=\sum_{\mu}e_\mu(n)\sum_{p\in[n]_{2c}}\sum_{a,b}
     N^{\mu}_{ab}(n)\,\varphi_{\mu,a}(p,\upsilon)\,\varphi_{\mu,b}(p,\omega)
\end{equation}
with polynomials $D,e_\mu$ that are positive in the range of $n$ considered, and small
matrices $N^\mu(n)$.

The functions are built from differences. Let $p=(x_1,y_1,\dots,x_c,y_c)$, let $\pi$ be a
pattern and let $\Sigma$ be a set of $c$ of its blocks. Let $\Delta_{\pi,\Sigma}(p,\omega)$ be
the signed indicator that $\omega$ has pattern $\pi$ and that the letter of the $i$th block
in $\Sigma$ is $x_i$, with sign $+$, or $y_i$, with sign $-$; the total sign is the product
over $i$. Each $\varphi_{\mu,a}$ is a fixed integer combination of the
$\Delta_{\pi,\Sigma}(\tau p,\cdot)$ over permutations $\tau$ of the $c$ pairs: the sum for
$\mu=(c)$, the alternating sum for $\mu=(1^c)$, and
$2\,\mathrm{id}-(123)-(132)$, together with its translate by $(12)$, for $\mu=(2,1)$. For
$c=0$ it is the indicator of the pattern.

Each indicator fixes some entries of $p$. So the sum over $p$ in \eqref{eq:frame} is evaluated
by counting injective tuples with prescribed entries, and both sides are polynomials in $n$
depending only on the joint pattern of $(\upsilon,\omega)$. Consequently \eqref{eq:frame} is
again a finite list of identities in $\Z[n]$.

\begin{proposition}\label{prop:frame}
Suppose that \eqref{eq:frame} holds and that every $N^\mu(n)$ is positive semidefinite. Then
$\sum_{\upsilon,\omega}K(\upsilon,\omega)A_\upsilon^*XA_\omega\succeq0$ for every $X\succeq0$.
\end{proposition}
\begin{proof}
Put $\Psi_{\mu,a}(p)=\sum_\omega\varphi_{\mu,a}(p,\omega)A_\omega$. By \eqref{eq:frame},
$D(n)$ times the sum in question equals
$\sum_\mu e_\mu(n)\sum_p\sum_{a,b}N^\mu_{ab}(n)\Psi_{\mu,a}(p)^*X\Psi_{\mu,b}(p)$. For each
$\mu$ and $p$ the inner sum is positive semidefinite, by factoring $N^\mu(n)$.
\end{proof}

No property of Specht modules enters the proof. Representation theory only explains why an
identity of the form \eqref{eq:frame} can exist.

\subsection{Positivity for all $n$ and dyadic diagonal dominance}\label{sec:sdd}
Fix the smallest value $n_0$ to be covered and put $s=n-n_0$. After positive common factors are
removed, the block matrices are written as
\begin{equation}\label{eq:spoly}
  N^\mu(n)=\sum_{t}s^tC_{\mu,t},\qquad C_{\mu,t}\ \text{symmetric over }\Z .
\end{equation}
If every $C_{\mu,t}$ is positive semidefinite, then $N^\mu(n)\succeq0$ for all $n\ge n_0$.
Each $C_{\mu,t}$ is certified by the following lemma, stated in the operator form that the
formal proof uses.

\begin{lemma}\label{lem:sdd}
Let $C\in M_q(\R)$ be symmetric, let $T\in M_q(\R)$ be lower triangular with positive diagonal,
and suppose that $G=T^{T}CT$ satisfies $G_{ii}\ge\sum_{j\ne i}|G_{ij}|$ for every $i$. Then
$\sum_{a,b}C_{ab}Z_a^*XZ_b\succeq0$ for all $X\succeq0$ and all matrices $Z_1,\dots,Z_q$ of
compatible size.
\end{lemma}
\begin{proof}
Forward substitution shows that $T$ is injective, so $T$ has a right inverse $R$ with $TR=I$.
Put $Y_i=\sum_aR_{ia}Z_a$. Then $Z_a=\sum_iT_{ai}Y_i$, and
$\sum_{a,b}C_{ab}Z_a^*XZ_b=\sum_{i,j}G_{ij}Y_i^*XY_j$. Since $G$ is symmetric,
\begin{align*}
 \sum_{i,j}G_{ij}Y_i^*XY_j
 &=\sum_i\Big(G_{ii}-\sum_{j\ne i}|G_{ij}|\Big)Y_i^*XY_i\\
 &\quad+\sum_{i<j}|G_{ij}|\,(Y_i+\sigma_{ij}Y_j)^*X(Y_i+\sigma_{ij}Y_j),
\end{align*}
where $\sigma_{ij}\in\{1,-1\}$ is the sign of $G_{ij}$. Every term is positive semidefinite.
\end{proof}

In our certificates the entries of $T$ are dyadic rationals with few fractional bits. After
scaling by a power of two, the hypotheses of Lemma~\ref{lem:sdd} become finitely many equalities
and inequalities between integers. No division is needed, and no rational pivots occur.

\subsection{Forced kernels on the upper side}\label{sec:kernel}
At $A_1=\dots=A_n=I$ we have $W_{m,n}=I$ and $A_0=0$, so the left side of \eqref{eq:cert}
vanishes for $\varepsilon=+$. Every kernel $K_1^{(k)}$ must then annihilate the all-ones vector on
$\Omega_r$, which means a fixed vector in the trivial block with entries polynomial in $n$. This
condition has to be imposed exactly before rounding. The degeneracy is no worse than this. If
$A_j=I+H_j$ with $\sum_jH_j=0$, then
\begin{equation}\label{eq:hessian}
  W_{m,n}=I-\frac{m(m-1)}{2\,n(n-1)}\sum_{j}H_j^2+O\big(\max_j\norm{H_j}^3\big),
\end{equation}
because the first-order term vanishes and
$\sum_{i\ne j}H_iH_j=\big(\sum_jH_j\big)^2-\sum_jH_j^2$. On the lower side no kernel is forced.

\subsection{How the certificates were found}\label{sec:found}
The symmetry-reduced semidefinite programs were solved in floating point with Clarabel
\cite{Clarabel2024}. The kernels of Section~\ref{sec:kernel} were factored out. The solutions were
then rounded to rational data satisfying \eqref{eq:cert} exactly, in the spirit of Peyrl and
Parrilo \cite{PeyrlParrilo2008}, and organized as polynomials in $s$ as in \eqref{eq:spoly}. For
symmetry reduction of sums of squares see Gatermann and Parrilo \cite{GatermannParrilo2004}, and
for noncommutative sums of squares see Helton \cite{Helton2002} and Helton and McCullough
\cite{HeltonMcCullough2004}. None of this numerical work has to be trusted, since the final data
are checked exactly.
```

---

#### Part 3 of 5: Sections 4 and 5

```latex
%======================================================================
\section{Products of four and five matrices}\label{sec:m45}
%======================================================================

\subsection{Positive results}

\begin{proof}[Proof of Theorem~\ref{thm:m4} and of the positive part of Theorem~\ref{thm:m5}]
For $m=4$ and each sign there is a certificate of order $2$ whose entries are rational functions
of $n$ without poles for $n\ge4$. For $m=5$ and each sign there is one without poles for
$n\ge6$. Both are written in terms of $16$ word types of length at most $2$. In each case we
check \eqref{eq:cert} pattern by pattern as an identity of rational functions of $n$. We check
positivity of the isotypic blocks by an exact $LDL^{T}$ factorization whose pivots, after
clearing positive denominators, are polynomials in $s=n-n_0$ with nonnegative coefficients,
where $n_0=4$ for $m=4$ and $n_0=6$ for $m=5$. For $m=5$ there are $29$ nonzero pivots. Since
$n$ is an integer with $n\ge n_0$, all pivots are nonnegative, and \eqref{eq:twosided} follows.
Lemma~\ref{lem:reduction} gives \eqref{eq:RR1}. The coefficient lists are in the ancillary files
(Appendix~\ref{app:files}), and the complete argument is checked by the Lean kernel
(Section~\ref{sec:lean}).
\end{proof}

\begin{remark}
For $m=n=4$ some denominators such as $n-3$ equal $1$, and orbit sums over more than four
distinct letters are empty. The identity remains valid because each pattern sum is evaluated with
the polynomial $\ff nb$, which vanishes for integers $n<b$.
\end{remark}

\subsection{Failure at \texorpdfstring{$m=n=5$}{m=n=5} in dimension two}\label{sec:55}
Lai and Lim \cite{LaiLim2020} showed that \eqref{eq:RR1} fails at $m=n=5$. We give a $2\times2$
example with entries in $\Q(i)$ that can be checked by hand. Let
\begin{equation}\label{eq:w55}
\begin{gathered}
 A_1=\begin{pmatrix}2&0\\0&0\end{pmatrix},\qquad
 A_2=\begin{pmatrix}0&0\\0&2\end{pmatrix},\qquad
 A_3=\frac{24}{25}\begin{pmatrix}1&1\\1&1\end{pmatrix},\\
 A_4=\frac1{50}\begin{pmatrix}51&-24-45i\\-24+45i&51\end{pmatrix},\qquad
 A_5=\overline{A_4}.
\end{gathered}
\end{equation}
Since $51^2=24^2+45^2$, each $A_j$ is positive semidefinite of rank one. The sum is $5I$. The
matrices $50A_j$ have Gaussian integer entries.

\begin{proposition}\label{prop:55}
For \eqref{eq:w55} we have $W_{5,5}(A)\binom{1}{-1}=-\frac{78624}{78125}\binom{1}{-1}$.
Hence the lower bound in \eqref{eq:twosided}, and inequality \eqref{eq:RR1}, fail at $m=n=5$ for
every $d\ge2$.
\end{proposition}

\begin{proof}
Let $e_0,e_1$ be the standard basis. For $|\zeta|=1$ let $P_\zeta$ be the projection onto
$(1,\zeta)^{T}$. With $\zeta_1=1$, $\zeta_2=\frac{-8+15i}{17}$ and $\zeta_3=\overline{\zeta_2}$ we
have
\[
 A_1=2e_0e_0^*,\quad A_2=2e_1e_1^*,\quad A_3=\tfrac{48}{25}P_{\zeta_1},\quad
 A_4=\tfrac{51}{25}P_{\zeta_2},\quad A_5=\tfrac{51}{25}P_{\zeta_3}.
\]
Let $M$ be the sum over all $120$ orderings of the products of the five projections
$e_0e_0^*,e_1e_1^*,P_{\zeta_1},P_{\zeta_2},P_{\zeta_3}$, so that
\begin{equation}\label{eq:55scale}
  W_{5,5}(A)=\frac1{120}\cdot4\cdot\frac{48}{25}\cdot\Big(\frac{51}{25}\Big)^2M .
\end{equation}
Conjugation by the flip $e_0\leftrightarrow e_1$ maps $P_\zeta$ to $P_{\bar\zeta}$ and so permutes
the five projections. Hence $M$ commutes with the flip. Since $M$ is Hermitian,
$M=\alpha I+\gamma\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ with real
$\alpha,\gamma$, and we need $\alpha-\gamma$.

\emph{The off-diagonal entry.} Let $\gamma=e_1^*Me_0$. A product vanishes if $e_0e_0^*$ and
$e_1e_1^*$ are adjacent. For this entry it also vanishes if it starts with $e_0e_0^*$ or ends with
$e_1e_1^*$. Write $0$ and $1$ for these two projections and $j,k,l$ for the others, in any order.
Using $e_0^*P_\zeta e_0=\frac12$, $e_1^*P_\zeta e_0=\frac\zeta2$ and
$\ip{v_\zeta}{v_\eta}=\frac12(1+\bar\zeta\eta)$ for the unit vectors
$v_\zeta=(1,\zeta)^T/\sqrt2$, and putting $p=\sum_j\zeta_j$ and
$r=\sum_k\overline{\zeta_k}\prod_{j\ne k}\zeta_j$, the sums over the six orders of $j,k,l$ are
\[
\renewcommand{\arraystretch}{1.2}
\begin{array}{c|ccccccc}
\text{order} & 1jkl0 & 1j0kl & 1jk0l & j1kl0 & jk1l0 & j1k0l & j0k1l\\ \hline
\text{sum} & \frac{3p+r}4 & \frac{p+r}4 & \frac p2 & \frac p2 & \frac{p+r}4 & \frac p4 & \frac r4
\end{array}
\]
so $\gamma=\frac52p+r$. Here $p=1-\frac{16}{17}=\frac1{17}$ and
$r=1+2\re\zeta_2^2=1-\frac{322}{289}=-\frac{33}{289}$, hence
$\gamma=\frac5{34}-\frac{33}{289}=\frac{19}{578}$.

\emph{The trace.} The trace of a product depends only on the cyclic order, and each cyclic order
comes from $5$ orderings. In a nonvanishing cyclic order, $0$ and $1$ are separated by one letter
$j$ on one side and by $k,l$ on the other, and the trace is
$\frac18(\overline{\zeta_j}\zeta_k+\overline{\zeta_j}\zeta_l)$ or its conjugate. Summing over the
$12$ such orders gives
\[
 \Tr M=5\sum_{j<k}\re\overline{\zeta_j}\zeta_k
 =5\Big(-\frac{16}{17}+\frac{128}{289}-1\Big)=-\frac{2165}{289},
\]
so $\alpha=-\frac{2165}{578}$ and $\alpha-\gamma=-\frac{2184}{578}=-\frac{1092}{289}$.

By \eqref{eq:55scale} the eigenvalue of $W_{5,5}(A)$ on $\binom1{-1}$ is
$-\frac{499392}{1875000}\cdot\frac{1092}{289}=-\frac{1728\cdot1092}{1875000}
=-\frac{78624}{78125}$, and $78624>78125$. Remark~\ref{rem:dim} gives all $d\ge2$.
\end{proof}

%======================================================================
\section{Products of six and seven matrices}\label{sec:m67}
%======================================================================

\subsection{An equivariant family}\label{sec:family}
Let $n\ge3$, $z_j=e_j-\frac1n\one\in\R^n$ and $\Pi=I-\frac1n\one\one^T$. For real
$\beta,\kappa$ put
\begin{equation}\label{eq:family}
  A_j=I-\beta\Pi+\beta n\,z_jz_j^T+\kappa\big(\one z_j^T+z_j\one^T\big),\qquad 1\le j\le n .
\end{equation}
If $\beta$ and $\kappa$ are rational, so are the matrices. For $\beta=0$ and
$\kappa^2=\frac1{n-1}$ this is De Sa's construction \cite{DeSa2020}. For
$\kappa^2=\frac{1+\beta(n-2)}{n-1}$ it is the family of Zhong \cite[\S1.1]{Zhong2026}, with
$1-\beta$ in the role of the parameter $\alpha$ there. We also allow smaller $\kappa$.

\begin{lemma}\label{lem:familypsd}
We have $\sum_jA_j=nI$. If $-\frac1{n-2}\le\beta\le1$ and $(n-1)\kappa^2\le1+\beta(n-2)$, then
every $A_j$ is positive semidefinite.
\end{lemma}
\begin{proof}
The sum follows from $\sum_jz_j=0$ and $\sum_jz_jz_j^T=\Pi$. On the orthogonal complement of
$\spn\{\one,z_j\}$ the matrix $A_j$ acts as $1-\beta\ge0$. In the orthonormal basis
$\one/\sqrt n$, $z_j/|z_j|$ of that span, with $|z_j|^2=\frac{n-1}n$, it is
$\begin{pmatrix}1&\kappa\sqrt{n-1}\\ \kappa\sqrt{n-1}&1+\beta(n-2)\end{pmatrix}$, which is positive
semidefinite under the stated condition.
\end{proof}

\begin{lemma}\label{lem:transfer}
For every injective word $\omega$ of length $m$ we have
$\frac1n\one^TA_{\omega_1}\cdots A_{\omega_m}\one=c_m$, where
\begin{equation}\label{eq:rec}
  c_0=c_1=1,\qquad c_{j+2}=(2-2\beta)\,c_{j+1}-(1-2\beta+\kappa^2)\,c_j .
\end{equation}
Consequently $W_{m,n}(A)\one=c_m\one$. For $\beta=0$ we have $c_m=\re(1+i\kappa)^m$.
\end{lemma}
\begin{proof}
Let $x=c\one+\sum_{l\in L}b_lz_l$ and $b=\sum_{l\in L}b_l$, and let $i\notin L$. Since
$z_i^Tz_l=-\frac1n$ for $l\ne i$, we have $z_i^Tx=-\frac bn$, and therefore
\[
  A_ix=\Big(c-\frac{\kappa b}n\Big)\one+(1-\beta)\sum_{l\in L}b_lz_l+(\kappa nc-\beta b)z_i .
\]
So $(c,b)\mapsto\big(c-\frac{\kappa}nb,\ \kappa nc+(1-2\beta)b\big)$, independently of $i$ and $L$.
This linear map has trace $2-2\beta$ and determinant $1-2\beta+\kappa^2$, and Cayley--Hamilton gives
\eqref{eq:rec}, starting from $(c,b)=(1,0)$. Finally, $W_{m,n}(A)$ commutes with all permutation
matrices, so $\one$ is an eigenvector. For $\beta=0$ the eigenvalues of the map are $1\pm i\kappa$.
\end{proof}

Table~\ref{tab:lower} lists rational instances. Each satisfies the hypotheses of
Lemma~\ref{lem:familypsd}, and each value follows from \eqref{eq:rec} by integer arithmetic. The
matrices are $n\times n$ and satisfy $\sum_jA_j=nI$. So \eqref{eq:RR1} and the lower bound in
\eqref{eq:twosided} fail for these $(m,n)$ and every $d\ge n$.

\begin{table}[ht]
\centering\small
\caption{Rational witnesses against the lower bound: $W_{m,n}(A)\one=c_m\one$ with
$c_m<-1$.}\label{tab:lower}
\begin{tabular}{@{}cccll@{}}
\toprule
$(m,n)$ & $\beta$ & $\kappa$ & $c_m$ & decimal\\
\midrule
$(5,5)$ & $0$ & $1/2$ & $-19/16$ & $-1.1875$\\
$(6,6)$ & $0$ & $4/9$ & $-736255/531441$ & $-1.3854$\\
$(6,7)$ & $0$ & $2/5$ & $-15939/15625$ & $-1.0201$\\
$(7,7)$ & $0$ & $2/5$ & $-23323/15625$ & $-1.4927$\\
$(7,8)$ & $0$ & $4/11$ & $-2092327/1771561$ & $-1.1811$\\
$(7,9)$ & $1/25$ & $2/5$ & $-283320747/244140625$ & $-1.1605$\\
$(7,10)$ & $2/35$ & $2/5$ & $-271956717/262609375$ & $-1.0356$\\
$(7,10)$ & $11/200$ & $2/5$ & $-65667056049/62500000000$ & $-1.0507$\\
\bottomrule
\end{tabular}
\end{table}

De Sa's own parameters $\beta=0$, $\kappa^2=\frac1{n-1}$ give $-\frac{176}{125}$ at $(6,6)$,
$-\frac{235}{216}$ at $(6,7)$, and $-\frac{337}{216}$, $-\frac{64}{49}$, $-\frac{559}{512}$ at
$(7,7)$, $(7,8)$, $(7,9)$. At $(7,10)$ they give only $-\frac{664}{729}$, so $\beta>0$ is needed
there.

\subsection{The octahedral examples}\label{sec:octa}
Let $\pm x,\pm y,\pm z$ be the vertices of the regular octahedron on the Bloch sphere, and for a
vertex $v$ let $P_v\in M_2(\C)$ be the corresponding rank-one projection. Explicitly, the matrices
$2P_v$ are
\[
 \begin{pmatrix}1&\pm1\\\pm1&1\end{pmatrix},\qquad
 \begin{pmatrix}1&\mp i\\\pm i&1\end{pmatrix},\qquad
 \begin{pmatrix}2&0\\0&0\end{pmatrix},\ \begin{pmatrix}0&0\\0&2\end{pmatrix}.
\]
Let $\psi_v$ be a unit vector in the range of $P_v$, and let $Q_v\in M_3(\C)$ be the projection onto
$\psi_v\otimes\psi_v$ in the symmetric square $\mathrm{Sym}^2(\C^2)\cong\C^3$.

\begin{proposition}\label{prop:octa}
We have $W_{6,6}\big((2P_v)_v\big)=-\frac{16}{15}I_2$ and
$W_{6,6}\big((3Q_v)_v\big)=\frac{81}{80}I_3$. In both cases the six matrices sum to $6I$.
\end{proposition}
\begin{proof}
The binary octahedral group acts irreducibly on $\C^2$ and on $\mathrm{Sym}^2(\C^2)$ and permutes
the six projections. By Schur's lemma, $\sum_vP_v$, $\sum_vQ_v$ and the two sums over orderings are
scalar. Comparing traces gives $\sum_vP_v=3I_2$ and $\sum_vQ_v=2I_3$.

Consider a cyclic order $(v_1,\dots,v_6)$ of the vertices. The trace of $P_{v_1}\cdots P_{v_6}$ is
the cyclic product $\ip{\psi_{v_1}}{\psi_{v_2}}\cdots\ip{\psi_{v_6}}{\psi_{v_1}}$, which vanishes if
two cyclically consecutive vertices are antipodal. Otherwise the order is a Hamiltonian cycle along
the edges of the octahedron. Each factor has modulus $1/\sqrt2$, and the product has argument
$\pm\frac12\Theta$, where $\Theta$ is the solid angle enclosed by the geodesic hexagon
\cite{Bargmann1964}. The cycle cuts the surface into two discs. Each is triangulated with six
boundary vertices and no interior vertex, so it consists of four of the eight faces. Hence
$\Theta=4\cdot\frac\pi2=2\pi$, and the trace is $-\frac18$. For $Q_v$ all inner products are squared,
so the trace is $\frac1{64}$.

It remains to count the orderings of the six vertices in which no two cyclically consecutive
vertices are antipodal. The three axes form a word with two copies each of three letters and no
equal cyclic neighbors. There are $30$ such words without equal linear neighbors, and in $6$ of them
the first and last letters agree, which leaves $24$. Each of the three axes allows two choices, so
there are $24\cdot2^3=192$ orderings. Therefore the sum over orderings is
$\frac12\cdot192\cdot(-\frac18)I_2=-12I_2$ for $P$ and $\frac13\cdot192\cdot\frac1{64}I_3=I_3$ for
$Q$. Multiplying by $2^6/720$ and $3^6/720$ gives $-\frac{16}{15}$ and $\frac{81}{80}$.
\end{proof}

The value $\frac{81}{80}$ and the underlying configuration also appear in \cite{ErikssonM6}.

\subsection{Identity padding}

\begin{lemma}[identity padding]\label{lem:padding}
For all $A_1,\dots,A_m$ we have $W_{m+1,m+1}(A_1,\dots,A_m,I)=W_{m,m}(A_1,\dots,A_m)$. If
$\sum_iA_i=mI$, then the padded tuple sums to $(m+1)I$. In particular, the upper bound in
\eqref{eq:twosided} fails at $n=m$ for every $m\ge6$ and $d\ge3$, and the lower bound fails at $n=m$
for every $m\ge5$ and $d\ge2$.
\end{lemma}
\begin{proof}
Deleting $I$ from an ordering of the $m+1$ matrices gives an ordering of $A_1,\dots,A_m$, and each
one arises $m+1$ times. The last statement follows by induction from Propositions~\ref{prop:octa}
and~\ref{prop:55}.
\end{proof}

The padding law and its consequence for the upper bound are stated in \cite{ErikssonM6}, which also
lists unpadded diagonal witnesses for $7\le m\le20$. One of them, at $m=n=7$, uses three times the
projections onto the lines spanned by $(1,\xi^{j},\xi^{3j})$ with $\xi=e^{2\pi i/7}$ and
$0\le j\le6$. It gives $W_{7,7}=\frac{437}{360}I_3$, a larger violation than padding provides.

\subsection{Proof of Theorem~\ref{thm:m6}}\label{sec:proof6}

\begin{proof}
\emph{Failures.} At $n=6$ the lower bound fails for $d\ge2$ and the upper bound for $d\ge3$, by
Proposition~\ref{prop:octa} and Remark~\ref{rem:dim}. At $n=7$ the lower bound fails for $d\ge7$ by
Table~\ref{tab:lower}.

\emph{Validity.} There are certificates of order $3$ for the lower bound with $n\ge8$ and for the
upper bound with $n\ge7$. They have the following form.
\begin{enumerate}[label=(\roman*)]
\item The kernel entries are of the form $a+b/n$ with $a,b\in\Q$. Moreover
$K_1^{(k)}(\upsilon,\omega)=K_0(\upsilon,\omega)$ whenever $\upsilon$ and $\omega$ both have length
three. This leaves $540$ distinct entries.
\item The identity \eqref{eq:cert} holds with zero residual on all $1156$ patterns of
\eqref{eq:bell}.
\item On the lower side put $s=n-8$. All $14$ block matrices have the form \eqref{eq:spoly}, and
every coefficient matrix $C_{\mu,t}$ passes the test of Lemma~\ref{lem:sdd}.
\item On the upper side put $s=n-7$. The same holds for $13$ of the $14$ blocks. The remaining one,
the trivial isotypic block of $K_1^{(k)}$ taken modulo the forced kernel of
Section~\ref{sec:kernel}, is certified separately at each $n=7,\dots,28$ and by one expansion in
$n-29$ for $n\ge29$.
\end{enumerate}
Lemma~\ref{lem:sdd} and Proposition~\ref{prop:frame} show that the kernels are positive, so
\eqref{eq:twosided} holds in the stated ranges. For $n\ge8$ both bounds hold, and
Lemma~\ref{lem:reduction} gives \eqref{eq:RR1}.
\end{proof}

\begin{remark}
The lower bound at $(6,8)$ holds with little room. For $\beta=\frac1{12}$ and
$\kappa^2=\frac3{14}$ the recurrence \eqref{eq:rec} gives
$c_6=-\frac{294151}{296352}\approx-0.99257$.
\end{remark}

\subsection{Proof of Theorem~\ref{thm:m7}}\label{sec:proof7}

\begin{proof}
\emph{Failures.} The lower bound fails at $n=7,8,9,10$ for $d\ge n$ by Table~\ref{tab:lower}. The
upper bound fails at $n=7$ for $d\ge3$ by Lemma~\ref{lem:padding}. At $n=8$ the ancillary files
contain eight rational positive semidefinite $9\times9$ matrices with $\sum_jA_j\preceq8I$ and a
rational vector whose Rayleigh quotient for $W_{7,8}(A)$ is at least $1.039877$ (\fillin{insert the
matrices or their generating parameters}).

\emph{Validity.} There are certificates of order $3$ for the lower bound with $n\ge11$ and for the
upper bound with $n\ge9$. They use the same blocks, the same frame identities and the same
positivity test as for $m=6$. Only the target pattern and the numerical data change. The conclusion
follows as in Section~\ref{sec:proof6}. These certificates are \mSevenLeanStatus.
\end{proof}

No part of the proofs of Theorems~\ref{thm:m4}--\ref{thm:m7} uses the general theorem of
\cite{Zhong2026}. In particular, the ranges $18\le n$ for $m=6$ and $32\le n$ for $m=7$ are covered
again, by a different method.
```

---

#### Part 4 of 5: Sections 6 and 7

```latex
%======================================================================
\section{Lower bounds for the threshold at finite \texorpdfstring{$m$}{m}}\label{sec:finite}
%======================================================================

\subsection{The phase condition}
We use the family \eqref{eq:family} with the largest admissible $\kappa$, that is,
\begin{equation}\label{eq:saturated}
  \kappa^2=\frac{1+\beta(n-2)}{n-1},\qquad -\frac1{n-1}<\beta<1 .
\end{equation}
This is exactly the one-parameter family introduced by Zhong \cite[\S1.1]{Zhong2026}.

\begin{lemma}\label{lem:closed}
Under \eqref{eq:saturated} put $\nu=\sqrt{(1-\beta)\big(\beta+\frac1{n-1}\big)}$ and define
$\rho>0$ and $\phi\in(0,\frac\pi2)$ by $1-\beta=\rho\cos\phi$ and $\nu=\rho\sin\phi$. Then
\[
 \rho^2=\frac{n(1-\beta)}{n-1},\qquad \sin^2\phi=\frac{1+\beta(n-1)}n,\qquad
 \rho=\frac{n}{n-1}\cos\phi,
\]
and the numbers $c_m$ of Lemma~\ref{lem:transfer} are
$c_m=\rho^m\big(\cos m\phi+\frac\beta\nu\sin m\phi\big)$.
\end{lemma}
\begin{proof}
The determinant in \eqref{eq:rec} is
$1-2\beta+\frac{1+\beta(n-2)}{n-1}=\frac{n(1-\beta)}{n-1}$, and subtracting $(1-\beta)^2$ gives
$\nu^2$. So the characteristic roots are $1-\beta\pm i\nu=\rho e^{\pm i\phi}$. The formulas for
$\rho^2$ and $\sin^2\phi$ follow, and dividing $\rho^2=\frac n{n-1}\rho\cos\phi$ by $\rho$ gives the
third. The solution of \eqref{eq:rec} with $c_0=1$ is $\rho^m(\cos m\phi+b\sin m\phi)$, and $c_1=1$
gives $b\nu=\beta$.
\end{proof}

\begin{proof}[Proof of Theorem~\ref{thm:finite}]
Let $\phi=\ell\pi/m\in(0,\frac\pi2)$ and define $\beta$ by $\sin^2\phi=\frac{1+\beta(n-1)}n$, so that
$-\frac1{n-1}<\beta<1$. Then \eqref{eq:saturated} defines a real $\kappa$, and
Lemma~\ref{lem:familypsd} applies. Since $m\phi=\ell\pi$, Lemma~\ref{lem:closed} gives
$c_m=(-1)^\ell\rho^m$ with $\rho=\frac n{n-1}\cos\frac{\ell\pi}m$. Finally $\rho>1$ if and only if
$\cos\phi>1-\frac1n$, which is \eqref{eq:criterion}. This proves the first statement.

Now let $\ell=1$, $m\ge5$ and $N=\frac1{1-\cos(\pi/m)}$. From $1-\cos x<\frac{x^2}2$ for $x\ne0$ we
get $N>\frac{2m^2}{\pi^2}>m$, where the last inequality holds because $m\ge5>\frac{\pi^2}2$. So
$\lceil N\rceil-1$ is an integer that is at least $m$ and less than $N$. The lower bound fails there,
and therefore $\nlow(m)\ge\lceil N\rceil\ge N>\frac{2m^2}{\pi^2}$.
\end{proof}

\begin{remark}[comparison with Zhong]\label{rem:zhong}
Zhong chooses the parameter so that the phase is $\theta=\frac{\ell\pi}{m-1}$ and obtains the
eigenvalue $(-1)^\ell\big(\frac n{n-1}\cos\theta\big)^{m-1}$. This gives failures for
$n<\frac1{1-\cos(\ell\pi/(m-1))}=\frac{2(m-1)^2}{\ell^2\pi^2}+O(1)$, and hence the constant
$2/\pi^2$ as $m\to\infty$. Taking $m\phi=\ell\pi$ instead replaces $m-1$ by $m$. The leading constant
is unchanged, but the range for fixed $m$ is larger. For $m=7$ and $\ell=1$ the bound on $n$ improves
from $7.46$ to $10.10$, which is what reaches $n=10$.
\end{remark}

\begin{remark}[upper bound]\label{rem:upper}
For $\ell=2$ the criterion \eqref{eq:criterion} is compatible with $n\ge m$ for every $m\ge20$, since
$\frac{m^2}{2\pi^2}>m$ there. It gives $\nup(m)>\frac{m^2}{2\pi^2}$ for all $m\ge20$. For small $m$
the examples in \cite{ErikssonM6} and Lemma~\ref{lem:padding} are stronger. In particular,
\cite{ErikssonM6} reports $\nup(20)\ge22$.
\end{remark}

\subsection{Small values and further improvement}
The value $m\phi=\pi$ is convenient but not optimal. Varying $\beta$ in \eqref{eq:rec} gives the
additional failures in Table~\ref{tab:finite}, so $\nlow(9)\ge18$ and $\nlow(10)\ge22$.

\begin{table}[ht]
\centering\small
\caption{Lower bounds for $\nlow(m)$ from \eqref{eq:nlow}, and saturated members of the family with
larger $n$ or an explicit rational value.}\label{tab:finite}
\begin{tabular}{@{}ccccccl@{}}
\toprule
$m$ & $\frac{2m^2}{\pi^2}$ & $\frac1{1-\cos(\pi/m)}$ & bound \eqref{eq:nlow} & $(m,n)$ & $\beta$ &
$c_m$\\
\midrule
$5$ & $5.07$ & $5.24$ & $6$ & & &\\
$6$ & $7.30$ & $7.46$ & $8$ & & &\\
$7$ & $9.93$ & $10.10$ & $11$ & $(7,10)$ & $\frac1{16}$ & $-\frac{1859375}{1769472}\approx-1.0508$\\
\addlinespace
$8$ & $12.97$ & $13.14$ & $14$ & $(8,13)$ & $\frac1{22}$ &
$-\frac{7518028007}{7256313856}\approx-1.0361$\\
\addlinespace
$9$ & $16.41$ & $16.58$ & $17$ & $(9,17)$ & $\frac1{20}$ & $\approx-1.0046$\\
\addlinespace
$10$ & $20.26$ & $20.43$ & $21$ & $(10,21)$ & $\frac1{25}$ &
$-\frac{19103419735776}{19073486328125}\approx-1.0016$\\
\bottomrule
\end{tabular}
\end{table}

\begin{corollary}\label{cor:exact}
For $1\le m\le7$ we have $\nlow(m)=\max\big\{m,\big\lceil\frac1{1-\cos(\pi/m)}\big\rceil\big\}$. For
$m=9$ and $m=10$ the right-hand side is not the threshold.
\end{corollary}
\begin{proof}
For $m\le3$ this is the known case. For $m=4,5,6,7$ the right-hand side is $4,6,8,11$, in agreement
with Theorems~\ref{thm:m4}--\ref{thm:m7}. The last statement follows from Table~\ref{tab:finite}.
\end{proof}

%======================================================================
\section{The symmetrized inequality}\label{sec:sym}
%======================================================================

\subsection{Notation}
For positive semidefinite $B_1,\dots,B_n\in M_d(\C)$ let
\[
 \Ewo^{(k)}=\frac1{\ff nk}\sum_{\text{distinct}}B_{i_k}\cdots B_{i_1}B_{i_1}\cdots B_{i_k},\qquad
 \Ewr^{(k)}=\frac1{n^k}\sum_{(i_1,\dots,i_k)\in[n]^k}B_{i_k}\cdots B_{i_1}B_{i_1}\cdots B_{i_k}.
\]
Both matrices are positive semidefinite, so \eqref{eq:RR2} says
$\lmax(\Ewo^{(k)})\le\lmax(\Ewr^{(k)})$. With $\Phi(X)=\frac1n\sum_iB_iXB_i$ we have
$\Ewr^{(k)}=\Phi^k(I)$. In contrast to the first inequality, the right-hand side is not a power of
$\norm{\frac1n\sum_iB_i}$.

\subsection{A two-parameter family}\label{sec:wvfamily}
Let $z_j=e_j-\frac1n\one\in\R^n$. For real $g,q$ put
\begin{equation}\label{eq:Bj}
  B_j=I+(g-1)\Big(\frac1n\one\one^T+\frac n{n-1}z_jz_j^T\Big)+q\big(\one z_j^T+z_j\one^T\big).
\end{equation}
On the orthonormal pair $\one/\sqrt n$, $z_j/|z_j|$ this is
$\left(\begin{smallmatrix}g&h\\h&g\end{smallmatrix}\right)$ with $h=q\sqrt{n-1}$, and it is the
identity on the orthogonal complement. So $B_j\succeq0$ if and only if $g\ge|h|$, that is, $g\ge0$ and
$g^2\ge(n-1)q^2$. For $g=h=\frac1{\sqrt2}$ these are the matrices of De Sa \cite{DeSa2020}, for which
$\sum_jB_j^2=nI$. For the rational parameters below $\sum_jB_j^2$ is \emph{not} a multiple of $I$, so
$\Ewr^{(k)}$ has to be computed as well.

\begin{lemma}\label{lem:wr}
We have $\Ewr^{(k)}=x_k\,\frac1n\one\one^T+y_k\big(I-\frac1n\one\one^T\big)$, where $x_0=y_0=1$ and
\[
 x_{t+1}=g^2x_t+h^2y_t,\qquad y_{t+1}=\frac{n-2}{n-1}\,y_t+\frac{h^2x_t+g^2y_t}{n-1}.
\]
\end{lemma}
\begin{proof}
Let $X=x\frac1n\one\one^T+y(I-\frac1n\one\one^T)$. On the pair above, $B_jXB_j$ has diagonal entries
$g^2x+h^2y$ and $h^2x+g^2y$ and off-diagonal entries $gh(x+y)$. On the complement it is $y$. Averaging
over $j$, the off-diagonal parts cancel because $\sum_jz_j=0$, and
$\frac1n\sum_j|z_j|^{-2}z_jz_j^T=\frac1{n-1}\big(I-\frac1n\one\one^T\big)$.
\end{proof}

\begin{lemma}\label{lem:wo}
We have $\Ewo^{(k)}\one=N_k\one$, where $(a_0,b_0,N_0)=(1,0,1)$ and
\begin{align*}
 a_{t+1}&=g\,a_t-q\,b_t,\qquad b_{t+1}=b_t+q\,a_t-\frac{g-1}{n-1}\,b_t,\\
 N_{t+1}&=N_t+(g^2+h^2-1)\Big(a_t^2+\frac{b_t^2}{n-1}\Big)-4gq\,a_tb_t .
\end{align*}
\end{lemma}
\begin{proof}
Let $u=\one/\sqrt n$ and $\hat z_j=z_j/|z_j|$, so that $\ip{\hat z_j}{\hat z_l}=-\frac1{n-1}$ for
$j\ne l$. For distinct indices, $u^TB_{i_k}\cdots B_{i_1}B_{i_1}\cdots B_{i_k}u$ is the squared norm of
the vector obtained from $u$ by applying $B_{i_k},\dots,B_{i_1}$ in turn. Suppose the current vector is
$x=au+\sum_{l\in L}\gamma_l\hat z_l$ with $\sum_l\gamma_l=b\sqrt{n-1}$, and let $j\notin L$. Then
$\ip{\hat z_j}x=-\frac b{\sqrt{n-1}}$. By \eqref{eq:Bj} the $u$-coordinate of $B_jx$ is
$ga-\frac{hb}{\sqrt{n-1}}=ga-qb$. The coefficient of the new vector $\hat z_j$ is
$ha-(g-1)\frac b{\sqrt{n-1}}$, which gives the recursion for $b$. The squared norm changes by
$x^T(B_j^2-I)x$, and $B_j^2-I$ acts on $\spn\{u,\hat z_j\}$ as
$\left(\begin{smallmatrix}g^2+h^2-1&2gh\\2gh&g^2+h^2-1\end{smallmatrix}\right)$ and vanishes on the
complement. The result does not depend on the chosen indices, and $\one$ is an eigenvector of
$\Ewo^{(k)}$ by symmetry.
\end{proof}

All quantities in Lemmas~\ref{lem:wr} and~\ref{lem:wo} are rational when $g,q\in\Q$, because
$h^2=(n-1)q^2$. Inequality \eqref{eq:RR2} fails whenever $N_k>\max\{x_k,y_k\}$.

\begin{proof}[Proof of Theorem~\ref{thm:wv}]
Let $k=n=7$, $g=\frac7{10}$ and $q=\frac27$. Then
$g^2-(n-1)q^2=\frac{49}{100}-\frac{24}{49}=\frac1{4900}>0$, so each $B_j$ is positive definite. The
matrices $980B_j$ have integer entries: $1166$ in position $(j,j)$, $851$ in the other diagonal
positions, $200$ in the off-diagonal positions of row and column $j$, and $-129$ elsewhere. The
recursions give
\begin{align*}
 N_7&=\frac{8443509232563857478522988903}{8681255332467200000000000000}\approx0.972614,\\
 \max\{x_7,y_7\}=y_7&=\frac{8373425705724868418913806423}{8681255332467200000000000000}
   \approx0.964541 ,
\end{align*}
while $x_7\approx0.936881$. The ratio is $\approx1.008370$. For $k=8$ the same family gives the ratios
$1.085653$ at $n=8$, with $(g,q)=(\fillin{g},\fillin{q})$, and $1.003182$ at $n=9$, with
$(g,q)=(\fillin{g},\fillin{q})$; the exact values are in the ancillary files. Replacing $B_j$ by
$B_j\oplus0$ gives all larger $d$.
\end{proof}

For $g=h=\frac1{\sqrt2}$ the recursion of Lemma~\ref{lem:wo} also gives $N_7\approx1.0224$ at $(7,7)$,
$N_8\approx1.0063$ at $(8,9)$ and De Sa's value $N_{10}\approx1.183$ at $(10,10)$. There
$\Ewr^{(k)}=I$, but the entries are irrational.

\subsection{The case \texorpdfstring{$k=2$}{k=2}}\label{sec:k2}
Let $P=\sum_aB_a^2$, $Q=\sum_aB_a^4$, $T=\sum_bB_bPB_b$ and $V=T-Q=\sum_{a\ne b}B_bB_a^2B_b$. Then
$n^2\Ewr^{(2)}=T$ and $n(n-1)\Ewo^{(2)}=V$, and \eqref{eq:RR2} for $k=2$ reads
\begin{equation}\label{eq:k2}
  \lmax(V)\le\Big(1-\frac1n\Big)\lmax(T).
\end{equation}

\begin{remark}[the operator order is not enough]\label{rem:loewner}
The stronger statement $\Ewo^{(2)}\preceq\Ewr^{(2)}$ is equivalent to $V\preceq(n-1)Q$ and is false for
every $n\ge2$. Take $B_1=\left(\begin{smallmatrix}1&0\\0&0\end{smallmatrix}\right)$ and
$B_2=\dots=B_n=\frac14\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)$. The $(2,2)$ entry of
$\Ewr^{(2)}-\Ewo^{(2)}$ is $-\frac1{32n^2}$. A proof of \eqref{eq:k2} must therefore use the
normalization $\lmax(T)\le1$ with multipliers that are not constant.
\end{remark}

The operator order does suffice under a spectral condition.

\begin{proposition}\label{prop:spread}
Let $\mu$ be the smallest nonzero eigenvalue among all $B_a^2$. If $\lmax(P)\le n\mu$, then
$\Ewo^{(2)}\preceq\Ewr^{(2)}$. This applies whenever $B_a=rP_a$ with orthogonal projections $P_a$ of any
rank and a common scalar $r\ge0$.
\end{proposition}
\begin{proof}
We have $T=\sum_bB_bPB_b\preceq\lmax(P)\sum_bB_b^2=\lmax(P)P$, and $B_a^4\succeq\mu B_a^2$ gives
$Q\succeq\mu P$. Hence $T\preceq nQ$, which means $V=T-Q\preceq(n-1)Q$. For $B_a=rP_a$ with $r>0$ we
have $\mu=r^2$ and $P\preceq nr^2I$. The case $r=0$ is trivial.
\end{proof}

\begin{proof}[Proof of Theorem~\ref{thm:k2}]
By homogeneity we may assume $T\preceq I$. For each $3\le n\le28$ the ancillary files contain a rational
certificate
\begin{equation}\label{eq:k2cert}
 \Big(1-\frac1n\Big)I-V=\sum_tf_t^*f_t+\sum_{a=1}^n\sum_tg_{a,t}^*B_ag_{a,t}+\sum_th_t^*(I-T)h_t
\end{equation}
with $\deg f_t\le3$, $\deg g_{a,t}\le2$ and $\deg h_t\le1$, where the sums of squares are given by
symmetry-reduced rational Gram matrices. Each identity and each positivity statement was verified in
exact arithmetic. Evaluating \eqref{eq:k2cert} at matrices with $T\preceq I$ gives \eqref{eq:k2}.
\end{proof}

\begin{remark}[numerical observations]\label{rem:k2num}
The restriction $n\le28$ comes from the relaxation, not from a known counterexample. In floating point,
the optimal value of the relaxation defined by \eqref{eq:k2cert} exceeds $1-\frac1n$ for the first time
at $n=29$, by about $4.6\cdot10^{-6}$, and by about $1.5\cdot10^{-3}$ at $n=100$. The next relaxation,
with all degrees raised by one, is also not tight at $n=60$. These are numerical statements and are not
used in any proof.
\end{remark}
```

---

#### Part 5 of 5: Sections 8 and 9, appendix, end of document

```latex
%======================================================================
\section{Formal verification}\label{sec:lean}
%======================================================================

\subsection{What is formalized}
The development uses Lean~4 \cite{Lean4} at version \texttt{v4.36.0} and Mathlib \cite{Mathlib2020} at
the revision pinned in the repository manifest (\repoURL, commit \repoCommit).
Table~\ref{tab:status} lists the status of each result.

\begin{table}[ht]
\centering\small
\caption{Verification status. ``Lean'' means accepted by the Lean kernel with no \texttt{sorry}.
``Exact $\Q$'' means checked by programs in exact rational arithmetic that share no code with the
programs that generated the data.}\label{tab:status}
\begin{tabular}{@{}>{\raggedright\arraybackslash}p{0.52\textwidth}l
                 >{\raggedright\arraybackslash}p{0.23\textwidth}@{}}
\toprule
Result & Lean module & Status\\
\midrule
Theorem~\ref{thm:m4}, $m=4$ & \texttt{RechtRe4} & Lean\\
Theorem~\ref{thm:m5}, $m=5$ & \texttt{RechtRe5} & Lean\\
Theorem~\ref{thm:m6}, $m=6$ & \texttt{RechtRe6} & Lean\\
Theorem~\ref{thm:m7}, $m=7$, validity and the witness at $(7,8)$ & \texttt{RechtRe7} &
  \mSevenLeanShort\\
Theorem~\ref{thm:m7}, lower-side failures & \texttt{RechtRe7} & proof in text; \mSevenLeanShort\\
Theorem~\ref{thm:finite}, Table~\ref{tab:finite} & none & proof in text\\
Theorem~\ref{thm:wv}, $(7,7)$ & \texttt{WeakVar77} & Lean\\
Theorem~\ref{thm:wv}, $(8,8)$ and $(8,9)$ & none & exact $\Q$\\
Theorem~\ref{thm:k2}, $k=2$, $3\le n\le28$ & none & exact $\Q$\\
\bottomrule
\end{tabular}
\end{table}

For $m=5$ the formal development contains its own $2\times2$ counterexample with Gaussian integer
entries. It need not coincide with \eqref{eq:w55}, which was chosen so that it can be checked by hand.

\subsection{Statements}
In mathematical notation, the main formal theorem for $m=6$ reads as follows. For all natural numbers
$n\ge8$ and $d$, and every $A:\mathrm{Fin}\,n\to M_d(\C)$ with each $A_i$ positive semidefinite,
\[
 \norm{\frac1{\ff n6}\sum_{\omega:\mathrm{Fin}\,6\hookrightarrow\mathrm{Fin}\,n}
   A_{\omega(0)}\cdots A_{\omega(5)}}\le\norm{\frac1n\sum_iA_i}^6 ,
\]
where the norm is the one of \texttt{Matrix.Norms.L2Operator}. The one-sided bounds for $n\ge8$ and
$n\ge7$, and the counterexamples, are separate theorems. The statements for $m=4$ and $m=5$ have the same
form. The theorem in \texttt{WeakVar77} asserts the existence of seven real positive semidefinite
$7\times7$ matrices that violate \eqref{eq:RR2} for $k=7$. The exact Lean statements are collected in one
file of the repository, so that a reader can compare them with this paper without reading any proofs.

\subsection{Structure of the proof for \texorpdfstring{$m=6$}{m=6}}
The proof has a generic part, shared with $m=7$, and a data part.
\begin{enumerate}[label=(\roman*)]
\item \emph{Patterns.} Sums over all words of a fixed length are grouped by restricted growth string.
This is proved once, for all $n$. The identity \eqref{eq:cert} then becomes $1156$ identities between
polynomials in $n$, represented as lists of integers.
\item \emph{Frame bridge.} The identity \eqref{eq:frame} is checked in the same representation. The only
combinatorial input is the number of injective tuples with prescribed entries. No representation theory
is formalized.
\item \emph{Positivity.} The hypotheses of Lemma~\ref{lem:sdd} are checked by a program on lists of
integers, which is proved to imply positivity in operator form. The matrices $T$ and $T^TCT$ are part of
the data, so the kernel checks products of integer matrices and never searches.
\item \emph{Norm bridge.} The equivalence \eqref{eq:bridge} and the scaling argument of
Lemma~\ref{lem:reduction} give the statement about norms.
\end{enumerate}
The finite checks are discharged by \texttt{decide +kernel}, which evaluates a decision procedure inside
the kernel. We do not use \texttt{native\_decide}, which would add trust in the compiler. The development
for $m=6$ has $168$ modules, or $182$ including the shared core \texttt{RechtReL7Core}. It was accepted by
a full kernel replay.

\subsection{The \texorpdfstring{$(7,7)$}{(7,7)} counterexample}
The module \texttt{WeakVar77} proves the violation for the integer matrices $980B_j$ of
Section~\ref{sec:sym}. The symmetry under $S_7$ is used to compute both averages by short recursions, as in
Lemmas~\ref{lem:wr} and~\ref{lem:wo}. Neither the $5040$ permutations nor the $7^7$ functions are
enumerated.

\subsection{What has to be trusted}
For each formalized theorem, the command \texttt{\#print axioms} reports only \texttt{propext},
\texttt{Classical.choice} and \texttt{Quot.sound}, the standard axioms of Lean with Mathlib. The
remaining trust is in the Lean kernel, including its built-in arithmetic on large natural numbers, and in
the claim that the formal statements express what this paper says. For the results marked ``exact $\Q$''
one has to trust the checking programs in the ancillary files.
\ifmSevenLean\else
The data for $m=7$ passed two consecutive independent runs of such programs, with $73$ and $320$ checks.
\fi

%======================================================================
\section{Open problems}\label{sec:open}
%======================================================================

\begin{question}
What is the order of growth of $n_0(m)$? Theorem~\ref{thm:finite} and \cite[Thm.~1.2]{Zhong2026} give
\[
 \frac2{\pi^2}\le\liminf_{m\to\infty}\frac{n_0(m)}{m^2}
 \le\limsup_{m\to\infty}\frac{n_0(m)}{m^2}\le\frac12 .
\]
Zhong \cite{Zhong2026} suggests that the optimal constant may be $4/\pi^2$. By
Corollary~\ref{cor:exact}, the equivariant family on $\C^n$ accounts for $\nlow(m)$ exactly when $m\le7$.
Does this persist for larger $m$, or do equivariant families on other $S_n$-modules do better?
\end{question}

\begin{question}
Determine $n_0(8)$. The results above give $14\le n_0(8)\le32$. For $m=8$ certificates of order at least
$4$ are needed, and the largest isotypic block then grows from size $28$ to size $127$.
\end{question}

\begin{question}
What is the asymptotic behavior of $\nup(m)$? For $m=6$ and $m=7$ it is smaller than $\nlow(m)$, and the
extremal examples look different. Is $\nup(m)\le\nlow(m)$ for all $m\ge5$?
\end{question}

\begin{question}
Does the symmetrized inequality \eqref{eq:RR2} hold for $k=2$ and all $n\ge2$? Is there a proof that is
uniform in $n$? By Remark~\ref{rem:loewner} it cannot proceed through the operator order alone, and by
Remark~\ref{rem:k2num} a fixed low order of the natural relaxation appears to be insufficient.
\end{question}

\begin{question}
What is the smallest $k$ for which \eqref{eq:RR2} fails for some $n\ge k$? By Theorem~\ref{thm:wv} it is
at most $7$.
\end{question}

%======================================================================
\appendix
\section{Ancillary files}\label{app:files}
%======================================================================
The files are archived at \dataDOI\ and mirrored in the repository. They contain:
\begin{enumerate}[label=(\arabic*)]
\item the certificates for $m=4,5,6,7$ and both signs as exact integers, with a description of the format
and of the word types;
\item the matrices $T$ of Lemma~\ref{lem:sdd} and the forced kernel vectors of
Section~\ref{sec:kernel};
\item all counterexamples, including the $9\times9$ matrices for $(m,n)=(7,8)$ and the parameters and
exact values for $(k,n)=(8,8)$ and $(8,9)$;
\item the certificates \eqref{eq:k2cert} for $3\le n\le28$;
\item verification programs that recheck items (1)--(4) in exact arithmetic using only the standard
library of the language;
\item the Lean sources, with pinned toolchain and Mathlib revision, and a file that prints the axioms of
each main theorem.
\end{enumerate}

\section*{Acknowledgments and disclosure}
\fillin{acknowledgments and funding}

\fillin{edit as appropriate} Large language model assistants were used in this project for literature
search, for exploring constructions, for writing code and formal proofs, and for drafting text. The author
has checked the content and takes full responsibility for it.

\bibliographystyle{amsplain}
\bibliography{recht-re}

\end{document}
```

---

#### BibTeX file: save as `recht-re.bib`

```bibtex
@inproceedings{RechtRe2012,
  author    = {Recht, Benjamin and R{\'e}, Christopher},
  title     = {Toward a noncommutative arithmetic-geometric mean inequality:
               conjectures, case-studies, and consequences},
  booktitle = {Proceedings of the 25th Annual Conference on Learning Theory},
  series    = {Proceedings of Machine Learning Research},
  volume    = {23},
  pages     = {11.1--11.24},
  year      = {2012},
  note      = {arXiv:1202.4184}
}

@article{IKW2016,
  author  = {Israel, Arie and Krahmer, Felix and Ward, Rachel},
  title   = {An arithmetic-geometric mean inequality for products of three matrices},
  journal = {Linear Algebra and its Applications},
  volume  = {488},
  pages   = {1--12},
  year    = {2016},
  doi     = {10.1016/j.laa.2015.09.013},
  note    = {arXiv:1411.0333}
}

@article{Zhang2018,
  author  = {Zhang, Teng},
  title   = {A note on the matrix arithmetic-geometric mean inequality},
  journal = {Electronic Journal of Linear Algebra},
  volume  = {34},
  pages   = {283--287},
  year    = {2018},
  doi     = {10.13001/1081-3810.3555}
}

@inproceedings{LaiLim2020,
  author    = {Lai, Zehua and Lim, Lek-Heng},
  title     = {{Recht--R\'e} noncommutative arithmetic-geometric mean conjecture is false},
  booktitle = {Proceedings of the 37th International Conference on Machine Learning},
  series    = {Proceedings of Machine Learning Research},
  volume    = {119},
  pages     = {5608--5617},
  year      = {2020},
  note      = {arXiv:2006.01510}
}

@inproceedings{DeSa2020,
  author    = {De Sa, Christopher M.},
  title     = {Random reshuffling is not always better},
  booktitle = {Advances in Neural Information Processing Systems},
  volume    = {33},
  pages     = {5957--5967},
  year      = {2020}
}

@misc{Zhong2026,
  author = {Zhong, Yimin},
  title  = {When the noncommutative {AM-GM} inequality holds},
  year   = {2026},
  note   = {Preprint, arXiv:2610.04874v1, October 4, 2026}
}

@misc{Liu2026,
  author = {Liu, Zehua},
  title  = {A graph-theoretic approach to matrix {AM-GM}: counterexamples and sharp
            exponential bounds},
  year   = {2026},
  note   = {Preprint, arXiv:2611.07649v1, November 6, 2026}
}

@misc{Zhao2026,
  author = {Zhao, Jinze},
  title  = {A rank-one counterexample to a four-matrix operator-norm conjecture},
  year   = {2026},
  note   = {Preprint, arXiv:2612.13728v1, December 2, 2026}
}

@misc{ErikssonAIRR,
  author = {Eriksson, Lluis},
  title  = {Complete resolution of the degree-4 {Recht-Re} noncommutative {AM-GM}
            conjecture, globally sharp lower constants $c_4^*(n)$, and exact degree-5
            phase transition $n^*(5)=6$},
  year   = {2026},
  note   = {AIRR record ARR-2026-5YG0TT1H3V9EP97Z, December 8, 2026,
            \url{https://airr.science/}}
}

@misc{ErikssonM45,
  author = {Eriksson, Lluis},
  title  = {recht-re-m4-m5-lean4},
  year   = {2026},
  note   = {Software repository,
            \url{https://github.com/lluiseriksson/recht-re-m4-m5-lean4},
            commit [commit hash], accessed December 2026}
}

@misc{ErikssonM6,
  author = {Eriksson, Lluis},
  title  = {recht-re-upper-threshold-m6-bargmann-galois-fourier},
  year   = {2026},
  note   = {Software repository,
            \url{https://github.com/lluiseriksson/recht-re-upper-threshold-m6-bargmann-galois-fourier},
            commit [commit hash], accessed December 2026}
}

@article{Helton2002,
  author  = {Helton, J. William},
  title   = {``{P}ositive'' noncommutative polynomials are sums of squares},
  journal = {Annals of Mathematics},
  volume  = {156},
  number  = {2},
  pages   = {675--694},
  year    = {2002}
}

@article{HeltonMcCullough2004,
  author  = {Helton, J. William and McCullough, Scott A.},
  title   = {A {P}ositivstellensatz for non-commutative polynomials},
  journal = {Transactions of the American Mathematical Society},
  volume  = {356},
  number  = {9},
  pages   = {3721--3737},
  year    = {2004}
}

@article{GatermannParrilo2004,
  author  = {Gatermann, Karin and Parrilo, Pablo A.},
  title   = {Symmetry groups, semidefinite programs, and sums of squares},
  journal = {Journal of Pure and Applied Algebra},
  volume  = {192},
  number  = {1--3},
  pages   = {95--128},
  year    = {2004},
  note    = {arXiv:math/0211450}
}

@article{PeyrlParrilo2008,
  author  = {Peyrl, Helfried and Parrilo, Pablo A.},
  title   = {Computing sum of squares decompositions with rational coefficients},
  journal = {Theoretical Computer Science},
  volume  = {409},
  number  = {2},
  pages   = {269--281},
  year    = {2008}
}

@article{Bargmann1964,
  author  = {Bargmann, Valentine},
  title   = {Note on {W}igner's theorem on symmetry operations},
  journal = {Journal of Mathematical Physics},
  volume  = {5},
  pages   = {862--868},
  year    = {1964}
}

@misc{Clarabel2024,
  author = {Goulart, Paul J. and Chen, Yuwen},
  title  = {Clarabel: an interior-point solver for conic programs with quadratic objectives},
  year   = {2024},
  note   = {Preprint, arXiv:2405.12762}
}

@inproceedings{Lean4,
  author    = {de Moura, Leonardo and Ullrich, Sebastian},
  title     = {The {L}ean 4 theorem prover and programming language},
  booktitle = {Automated Deduction -- {CADE} 28},
  series    = {Lecture Notes in Computer Science},
  volume    = {12699},
  pages     = {625--635},
  publisher = {Springer},
  year      = {2021}
}

@inproceedings{Mathlib2020,
  author    = {{The mathlib Community}},
  title     = {The {L}ean mathematical library},
  booktitle = {Proceedings of the 9th {ACM} {SIGPLAN} International Conference on
               Certified Programs and Proofs},
  pages     = {367--381},
  publisher = {ACM},
  year      = {2020}
}
```

#### Closing Notes
The entries for Helton, Helton–McCullough, Bargmann, Lean 4 and Mathlib are from memory, so check their volumes and pages.

That's the whole manuscript. Please check three descriptions against your files, because I inferred them from your notes:
1. **Section 5.4, item (iv):** I read `U:Ak_0` as the trivial isotypic block of the A_k-localizer, taken modulo the forced kernel.
2. **Section 4.1:** I describe the m = 4 and m = 5 certificates as weighted squares on words of length at most 2, checked by LDLᵀ pivots.
3. **Section 5.5:** I say m = 7 uses the same blocks, frame identities and positivity test as m = 6. I did not claim the cubic-block collapse there.

When `RechtRe7` compiles, change `\mSevenLeanfalse` to `\mSevenLeantrue` in the preamble. That updates the abstract, introduction, proof and status table together.

If you send me the (7,8) matrices and the (g, q) values for (8,8) and (8,9), I can write those passages in full.