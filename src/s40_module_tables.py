"""Module tables of paper/recht_re_unified.tex and README.md.  File counts and SHA-256 digests are computed from the
files under AutoMath/ on every run and written between the GENERATED markers; nothing is copied by hand.
usage: python src/s40_module_tables.py [--check]      --check: write nothing, exit code 1 if a block is out of date"""
import hashlib, re, sys
from pathlib import Path
R = Path(__file__).resolve().parents[1]; A = R/'AutoMath'
# name, statement for the paper, statement for the README
MODULES = [
 ('RechtRe4', r'\eqref{eq:RR1} for $m=4$, all $n\ge4$, $d\ge1$', '`m = 4`: holds for `n ≥ 4`'),
 ('RechtRe5', r'\eqref{eq:RR1} for $m=5$, all $n\ge6$, $d\ge1$; failure for $n=5$, $d\ge2$', '`m = 5`: holds for `n ≥ 6`, fails for `n = 5`, `d ≥ 2`'),
 ('RechtRe5Upper', r'the upper bound for $m=n=5$, all $d\ge1$', '`m = 5`: the upper bound holds at `n = 5`'),
 ('RechtRe6', r'\eqref{eq:RR1} and the lower bound for $n\ge8$, the upper bound for $n\ge7$, and all failures in Theorem~\ref{thm:m6}', '`m = 6`: both one-sided thresholds and the failures at `n = 6, 7`'),
 ('RechtRe7', r'\eqref{eq:RR1} and the lower bound for $n\ge11$, the upper bound for $n\ge9$, and all failures in Theorem~\ref{thm:m7}', '`m = 7`: both one-sided thresholds and the failures at `n = 7, …, 10`'),
 ('RechtRe8', r'\eqref{eq:RR1} and the lower bound for $n\ge14$, the upper bound for $n\ge11$; failure of the first two for $8\le n\le13$, $d\ge n$, and of the third for $n=8,9,10$ and $d\ge36,45,55$', '`m = 8`: both one-sided thresholds and the failures at `n = 8, …, 13`'),
 ('UpperBoundFactor3', r'Theorem~\ref{thm:upper}', 'upper bound fails for `m ≥ 7`, `m ≤ n < 3/(1 - cos(2π/m))`, `d ≥ n(n-1)/2`'),
 ('WeakVar77', r'failure of \eqref{eq:RR2} for $k=n=7$, $d\ge7$', 'symmetrized inequality fails for `k = n = 7`, `d ≥ 7`'),
 ('WeakVarK2', r'failure of \eqref{eq:RR2} for $k=2$, all $n\ge52$, $d\ge n-1$', 'symmetrized inequality fails for `k = 2`, `n ≥ 52`, `d ≥ n - 1`'),
 ('WeakVarK2Sharp', r'failure of \eqref{eq:RR2} for $k=2$, all $n\ge39$, $d\ge1+n(n-1)$; Lemma~\ref{lem:K}, inequality \eqref{eq:K}', 'symmetrized inequality fails for `k = 2`, `n ≥ 39`, `d ≥ 1 + n(n-1)`; `LemmaK.lean`'),
 ('WeakVarK2Pos', r'\eqref{eq:RR2} for $k=2$, $2\le n\le38$, $d\ge1$; for $d\ge1+n(n-1)$ it holds if and only if $n\le38$', 'symmetrized inequality for `k = 2` holds for `2 ≤ n ≤ 38`; iff for `d ≥ 1 + n(n-1)`'),
 ('WeakVarSmallBand', r'Theorem~\ref{thm:bands}', 'symmetrized inequality fails for `k` comparable to `n` (three ranges)'),
 ('WeakVarAllK', r'Theorem~\ref{thm:allk}', 'symmetrized inequality fails for all `n ≥ k ≥ 61`, and for all `k ≥ 2`, `n, d ≥ 2^(31k)`'),
]
CORES = [('RechtReL7Core', r'used by \texttt{RechtRe5Upper}, \texttt{RechtRe6}, \texttt{RechtRe7}, \texttt{RechtRe8} and \texttt{WeakVarK2Pos}', 'pattern sums, frame identities and the integer positivity check'), ('RechtReP0Core', r'used by \texttt{RechtRe8}', 'certificates on words without repeated letters')]
AXIOMS = ('propext', 'Classical.choice', 'Quot.sound')
def digest(n): return hashlib.sha256((A/n/'Statement.lean').read_bytes()).hexdigest()
def files(n): return len(list((A/n).rglob('*.lean')))+(A/(n+'.lean')).is_file()
def tex_modules():
    rows = '\n\\addlinespace\n'.join(r'\texttt{%s} & %s & $%d$\\' % (n, t, files(n)) for n, t, _ in MODULES)
    core = '\n\\addlinespace\n'.join(r'\texttt{%s} & shared core, no main theorem; %s & $%d$\\' % (n, t, files(n)) for n, t, _ in CORES)
    return r'''\begin{table}[ht]
\centering\footnotesize
\caption{The Lean developments. The statements about \eqref{eq:RR2} are over $\R$. ``Files'' counts the source files of each
development without its imports. The digests of the formal statements are in Table~\ref{tab:digests}.}\label{tab:modules}
\begin{tabular}{@{}l>{\raggedright\arraybackslash}p{0.62\textwidth}r@{}}
\toprule
Name & Main theorem & Files\\
\midrule
%s
\midrule
%s
\bottomrule
\end{tabular}
\end{table}''' % (rows, core)
def tex_digests():
    return r'''\begin{table}[ht]
\centering\scriptsize
\caption{SHA-256 digests of the formal statements. For each of the %d theorems the list of axioms reported by Lean is
$\{$%s$\}$.}\label{tab:digests}
\begin{tabular}{@{}ll@{}}
\toprule
Name & Digest of \texttt{Statement.lean}\\
\midrule
%s
\bottomrule
\end{tabular}
\end{table}''' % (len(MODULES), ', '.join(r'\texttt{%s}' % a for a in sorted(AXIOMS)), '\n'.join(r'\texttt{%s} & \texttt{%s}\\' % (n, digest(n)) for n, _, _ in MODULES))
def readme_modules():
    t = ['| Directory | Main theorem | Files |', '|---|---|---|']+['| `AutoMath/%s` | %s | %d |' % (n, s, files(n)) for n, _, s in MODULES]
    t += ['', 'Two shared cores have no main theorem of their own:', '', '| Directory | Content | Files |', '|---|---|---|']+['| `AutoMath/%s` | %s | %d |' % (n, s, files(n)) for n, _, s in CORES]
    return '\n'.join(t+['', 'SHA-256 digests of the formal statements:', '', '| File | SHA-256 |', '|---|---|']+['| `AutoMath/%s/Statement.lean` | `%s` |' % (n, digest(n)) for n, _, _ in MODULES])
def fill(text, name, block, l, r):
    pat = re.compile(r'(%s BEGIN GENERATED %s [^\n]*\n).*?(%s END GENERATED %s\b)' % (re.escape(l), name, re.escape(l), name), re.S); assert len(pat.findall(text)) == 1, name
    return pat.sub(lambda m: m[1]+block+'\n'+m[2], text)
def expected():
    """(path, current text, text with fresh blocks)"""
    out = []
    for f, blocks, l in ((R/'paper/recht_re_unified.tex', (('modules', tex_modules()), ('digests', tex_digests())), '%'), (R/'README.md', (('modules', readme_modules()),), '<!--')):
        t = f.read_text(encoding='utf-8').replace('\r\n', '\n'); u = t
        for n, b in blocks: u = fill(u, n, b, l, '')
        out.append((f, t, u))
    return out
if __name__ == '__main__':
    known = {n for n, *_ in MODULES+CORES}; dirs = {p.name for p in A.iterdir() if p.is_dir()}; assert dirs == known, dirs ^ known
    stale = [f for f, t, u in expected() if t != u]
    if '--check' not in sys.argv:
        for f, t, u in expected(): f.write_text(u, encoding='utf-8', newline='\n')
    print('%d main developments, %d cores, %d files; %s: %s' % (len(MODULES), len(CORES), sum(files(n) for n in known), 'out of date' if '--check' in sys.argv else 'updated', [f.name for f in stale] or 'none'), flush=True)
    sys.exit(1 if stale and '--check' in sys.argv else 0)
