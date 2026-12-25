"""Checks paper/recht_re_unified.tex, paper/recht-re.bib, paper/SPLIT_PLAN.md, README.md and articles/RechtRe_unified_zh.md.
Structure : citations, references, labels, braces, environments, table widths, macros, placeholders, wording.
Numbers   : every rational number and long decimal printed in the paper is recomputed exactly here, most of them from
            the matrices themselves; a printed number that is neither recomputed nor in the short structural list fails.
Lean      : digests, file counts and axiom lists against the files under AutoMath/ and workspace/s40_axioms.json.
Documents : digests, links, script names, theorem names and wording in README.md, SPLIT_PLAN.md and the Chinese article.
Checks marked [float] are plausibility checks in floating point, not proofs.
usage: python src/check_unified_paper.py [out.json]      exit code 0 iff everything passes"""
import os; os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import re, sys, json, math, time, hashlib, itertools
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from pathlib import Path
import numpy as np
R = Path(__file__).resolve().parents[1]; W = R/'workspace'
TEX = (R/'paper/recht_re_unified.tex').read_text(encoding='utf-8').replace('\r\n', '\n')
BIB = (R/'paper/recht-re.bib').read_text(encoding='utf-8').replace('\r\n', '\n')
BODY = '\n'.join(re.sub(r'(?<!\\)%.*', '', l) for l in TEX.split('\n'))

# ---------------------------------------------------------------- exact linear algebra
def integral(As):
    """common denominator D and object arrays D*A"""
    D = math.lcm(*[F(z).denominator for A in As for r in A for z in r])
    return D, [np.array([[int(F(z)*D) for z in r] for r in A], dtype=object) for A in As]
def pd(M, strict=True):
    """LDL^T over Q; strict: positive definite, else positive semidefinite"""
    X = [[F(int(z)) if not isinstance(z, F) else z for z in r] for r in M]; n = len(X)
    for p in range(n):
        h = X[p][p]
        if h < 0 or (h == 0 and (strict or any(X[p][p:]))): return False
        if h:
            for i in range(p+1, n):
                f = X[i][p]/h
                if f: X[i] = [u-f*v for u, v in zip(X[i], X[p])]
    return True
def w_vec(As, m, v):
    """W_{m,n}(A) v by recursion over subsets of the index set"""
    D, B = integral(As); n = len(B); cur = {0: np.array([int(z) for z in v], dtype=object)}
    for _ in range(m):
        nx = {}
        for S, x in cur.items():
            for j in range(n):
                if not S >> j & 1:
                    y = B[j].dot(x); k = S | 1 << j; nx[k] = nx[k]+y if k in nx else y
        cur = nx
    den = D**m*math.perm(n, m); return [F(int(z), den) for z in sum(cur.values())]
def e_wo(As, k):
    D, B = integral(As); n = len(B); cur = {0: np.array(np.eye(len(B[0]), dtype=int), dtype=object)}
    for _ in range(k):
        nx = {}
        for S, X in cur.items():
            for j in range(n):
                if not S >> j & 1: y = B[j].dot(X).dot(B[j]); t = S | 1 << j; nx[t] = nx[t]+y if t in nx else y
        cur = nx
    return sum(cur.values()), D**(2*k)*math.perm(n, k)
def e_wr(As, k):
    D, B = integral(As); n = len(B); X = np.array(np.eye(len(B[0]), dtype=int), dtype=object)
    for _ in range(k): X = sum(b.dot(X).dot(b) for b in B)
    return X, D**(2*k)*n**k
def two(m, b, K):
    a, c = F(1), F(1)
    for _ in range(m-1): a, c = c, (2-2*b)*c-(1-2*b+K)*a
    return c
def three(m, b, K, M):
    c, s, t = F(1), F(0), F(0)
    for _ in range(m): c, s, t = c-K*s, c+(1-2*b)*s-M*t, s+t
    return c
def fam1(n, b, k):
    z = [[F(int(i == j))-F(1, n) for i in range(n)] for j in range(n)]
    return [[[int(i == l)-b*z[i][l]+b*n*z[j][i]*z[j][l]+k*(z[j][i]+z[j][l]) for l in range(n)] for i in range(n)] for j in range(n)]
def fam2(n, b, up, dn, eu, ed):
    """family with the two-row component on Q^n + Q^pairs. up*dn = kappa^2 and eu*ed = eps^2: only products of opposite
    couplings enter W 1, so (kappa^2,1) and (eps^2,1) give the same value as the symmetric matrices"""
    P = list(itertools.combinations(range(n), 2)); ix = {p: i for i, p in enumerate(P)}; N = len(P); z = lambda j, i: F(int(i == j))-F(1, n)
    def w(i, l):
        v = [F(2, (n-1)*(n-2))]*N; v[ix[min(i, l), max(i, l)]] += 1
        for a in (i, l):
            for c in range(n):
                if c != a: v[ix[min(a, c), max(a, c)]] -= F(1, n-2)
        return v
    out = []
    for j in range(n):
        A = [[F(int(r == c)) for c in range(n+N)] for r in range(n+N)]
        for r in range(n):
            for c in range(n): A[r][c] += -b*z(r, c)+b*n*z(j, r)*z(j, c)+up*z(j, c)+dn*z(j, r)
        for l in range(n):
            if l != j:
                for q, x in enumerate(w(j, l)): A[n+q][l] += ed*x; A[l][n+q] += eu*x
        out.append(A)
    return out

# ---------------------------------------------------------------- number tasks: each returns (list of (label, ok), list of printed values)
def t_w55():
    I = lambda a, b=0: (F(a), F(b)); add = lambda x, y: (x[0]+y[0], x[1]+y[1]); mul = lambda x, y: (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0])
    mm = lambda X, Y: [[add(mul(X[i][0], Y[0][j]), mul(X[i][1], Y[1][j])) for j in (0, 1)] for i in (0, 1)]
    msum = lambda Ms: [[(sum(M[i][j][0] for M in Ms), sum(M[i][j][1] for M in Ms)) for j in (0, 1)] for i in (0, 1)]
    c = F(24, 25); u = F(1, 50); cj = lambda M: [[(x, -y) for x, y in r] for r in M]
    A4 = [[I(51*u), I(-24*u, -45*u)], [I(-24*u, 45*u), I(51*u)]]
    A = [[[I(2), I(0)], [I(0), I(0)]], [[I(0), I(0)], [I(0), I(2)]], [[I(c)]*2]*2, A4, cj(A4)]
    def tot(As):
        Ps = []
        for p in itertools.permutations(range(5)):
            M = As[p[0]]
            for j in p[1:]: M = mm(M, As[j])
            Ps.append(M)
        return msum(Ps)
    S = msum(A); T = tot(A); lam = F(-78624, 78125); one = [[I(5), I(0)], [I(0), I(5)]]; k = 120
    ev = [(T[i][0][0]-T[i][1][0], T[i][0][1]-T[i][1][1]) for i in (0, 1)]
    scale = 4*F(48, 25)*F(51, 25)**2/120*120; al, ga = T[0][0][0]/(scale), T[1][0][0]/scale
    ok = [('A_j sum to 5I', S == one), ('51^2=24^2+45^2', 51**2 == 24**2+45**2), ('W55 (1,-1) eigenvalue -78624/78125 by 120 products', ev == [(k*lam, 0), (-k*lam, 0)]),
          ('alpha, gamma of Prop 55', al == F(-2165, 578) and ga == F(19, 578) and al-ga == F(-1092, 289) and T[1][0][1] == 0), ('p, r', 1-F(16, 17) == F(1, 17) and 1-F(322, 289) == F(-33, 289) and F(5, 34)-F(33, 289) == F(19, 578)),
          ('trace', 5*(-F(16, 17)+F(128, 289)-1) == F(-2165, 289)), ('final arithmetic', F(499392, 1875000)*F(1092, 289) == F(78624, 78125) == F(1728*1092, 1875000) and scale/120 == F(499392, 1875000))]
    V = [((-3, -2), (-2, 1)), ((2, -3), (2, -1)), ((1, -1), (3, 3)), ((-2, -3), (2, 1)), ((-1, -2), (-2, 3))]
    B = [[[mul(I(*v[i]), I(v[j][0], -v[j][1])) for j in (0, 1)] for i in (0, 1)] for v in V]; T = tot(B); b = 120*F(46, 5)**5
    det = (T[0][0][0]+b)*(T[1][1][0]+b)-(T[0][1][0]**2+T[0][1][1]**2)
    ok += [('Lean 2x2 witness: sum 46 I', msum(B) == [[I(46), I(0)], [I(0), I(46)]]), ('Lean 2x2 witness: lower bound violated', det < 0)]
    return ok, ['78624/78125', '2165/289', '2165/578', '2184/578', '1092/289', '499392/1875000', '1728*1092/1875000', '19/578', '322/289', '33/289', '128/289', 1728, 1092, 1875000, 78624, 78125]
def lower_row(m, n, b, k, c):
    A = fam1(n, b, k); v = w_vec(A, m, [1]*n)
    return [('lower (%d,%d) beta=%s: W1 = c1 from the matrices, c<-1, PSD, sum nI' % (m, n, b), v == [c]*n and c < -1 and two(m, b, k*k) == c and (n-1)*k*k <= 1+b*(n-2) and -F(1, n-2) <= b <= 1
             and all(sum(a[i][j] for a in A) == n*(i == j) for i in range(n) for j in range(n)))], [str(c)]
E24 = 10**24
LOW = [(5, 5, F(0), F(1, 2), F(-19, 16)), (6, 6, F(0), F(4, 9), F(-736255, 531441)), (6, 7, F(0), F(2, 5), F(-15939, 15625)), (7, 7, F(0), F(2, 5), F(-23323, 15625)),
       (7, 8, F(0), F(4, 11), F(-2092327, 1771561)), (7, 9, F(1, 25), F(2, 5), F(-283320747, 244140625)), (7, 10, F(2, 35), F(2, 5), F(-271956717, 262609375)),
       (7, 10, F(11, 200), F(2, 5), F(-65667056049, 62500000000)), (8, 8, F(0), F(377, 1000), F(-1645549008420832951725119, E24)), (8, 9, F(0), F(353, 1000), F(-1456068614166529924899839, E24)),
       (8, 10, F(1, 40), F(73, 200), F(-3317965843729037319, 2560000000000000000)), (8, 11, F(1, 40), F(7, 20), F(-30391674417, 25600000000)),
       (8, 12, F(1, 20), F(369, 1000), F(-1097366224484700937697759, E24)), (8, 13, F(1, 20), F(359, 1000), F(-1034824492725962075570079, E24))]
UPR = [(8, 8, F(1, 8), F(1, 2), F(61, 60), F(3240812423675807, 1728324864000000)), (8, 9, F(7, 40), F(21, 40), F(39, 40), F(4150452172715221, 2936012800000000)), (8, 10, F(1, 5), F(8, 15), F(19, 20), F(1463134094101, 1312200000000))]
UPS = [(6, 6, F(1, 5), F(19216, 15625), F(9, 25), F(16, 15)), (7, 7, F(1, 5), F(15332, 9375), F(1, 3), F(1)), (7, 8, F(1, 5), F(122432, 109375), F(11, 35), F(24, 25)), (8, 8, F(1, 5), F(138944, 78125), F(11, 35), F(24, 25)),
       (8, 9, F(0), F(65, 64), F(1, 8), F(7, 6)), (8, 9, F(1, 5), F(222973, 156250), F(3, 10), F(14, 15)), (8, 10, F(1, 5), F(30926416, 26796875), F(13, 45), F(32, 35))]
def upper_row(m, n, b, K, E, c, k=None, e=None):
    A = fam2(n, b, k or K, k or F(1), e or E, e or F(1)); N = len(A[0]); v = w_vec(A, m, [1]*n+[0]*(N-n))
    sat = K == (1+b*(n-2))/(n-1) and E == (1-b)*F(n-2, n-3)
    ok = v == [c]*n+[F(0)]*(N-n) and c > 1 and three(m, b, K, 2*n*E/((n-1)*(n-2))) == c and -F(1, n-2) <= b <= 1 and (n-1)*K <= 1+b*(n-2) and (n-3)*E <= (n-2)*(1-b) and (sat or k is not None)
    ok &= all(sum(a[i][j] for a in A) == n*(i == j) for i in range(N) for j in range(N))
    if k is not None: ok &= pd(A[0], strict=False)
    return [('upper (%d,%d) beta=%s: W1 = c1 from the matrices on Q^%d, c>1, PSD, sum nI' % (m, n, b, N), ok)], [str(c)]
def t_78():
    J = json.loads((W/'m7_witness_upper_n8_unital.json').read_text()); A = [np.array(a, dtype=object) for a in J['A']]; v = w_vec([[[F(int(z), 300) for z in r] for r in a] for a in A], 7, [1]+[0]*8)
    c = F(744640688957861019013, 734832000000000000000); src = (R/'AutoMath/RechtRe7/CounterexampleData.lean').read_text(encoding='utf-8')
    lean = [json.loads(re.search(r'def eightA%d : IMat := (\[\[.*?\]\])' % j, src, re.S)[1]) for j in range(8)]
    return [('(7,8) 9x9 witness: 8 integer matrices, sum 2400 I, positive definite', len(A) == 8 and (sum(A) == 2400*np.eye(9, dtype=int)).all() and all(pd(a) for a in A)), ('(7,8) first diagonal entry of W', v[0] == c > 1),
            ('(7,8) same matrices as in the Lean source', lean == [a.tolist() for a in A])], ['744640688957861019013/734832000000000000000', 2400, '1.01335']
WV = [(7, 7, F(7, 10), F(2, 7), F(1, 4900), 980, 'y', F(8443509232563857478522988903, 8373425705724868418913806423)),
      (8, 8, F(5, 7), F(4, 15), F(137, 11025), 735, 'x', F(481204757760360943806498662673465750966103, 443239991325545344187583419649839640994903)),
      (8, 9, F(17, 24), F(1, 4), F(1, 576), 576, 'x', F(1679781977877812251532988441963737, 1674453181888583053136276901330944))]
def t_wv(k, n, g, q, gap, D, side, ratio):
    z = [[F(int(i == j))-F(1, n) for i in range(n)] for j in range(n)]
    B = [[[int(i == l)+(g-1)*(F(1, n)+F(n, n-1)*z[j][i]*z[j][l])+q*(z[j][i]+z[j][l]) for l in range(n)] for i in range(n)] for j in range(n)]
    X, dx = e_wr(B, k); Y, dy = e_wo(B, k); y = F(int(X[0, 0]-X[0, 1]), dx); x = F(int(sum(X[0])), dx); N = F(int(sum(Y[0])), dy)
    ok = [('(k,n)=(%d,%d): averages from the matrices give the printed ratio' % (k, n), N/max(x, y) == ratio > 1 and (y > x) == (side == 'y') and len({int(s) for s in Y.sum(1)}) == 1), ('gap g^2-(n-1)q^2, integrality', g*g-(n-1)*q*q == gap > 0 and integral(B)[0] == D)]
    pr = [str(ratio.numerator)+'/'+str(ratio.denominator), str(gap), D, '%.6f' % float(ratio)]
    if n == 7:
        d = 8681255332467200000000000000
        ok += [('(7,7) printed N7, y7, x7', N == F(8443509232563857478522988903, d) and y == F(8373425705724868418913806423, d) and '%.6f %.6f %.6f' % (N, y, x) == '0.972614 0.964541 0.936881'),
               ('(7,7) entries of 980 B', [980*B[0][0][0], 980*B[0][1][1], 980*B[0][0][1], 980*B[0][1][2]] == [1166, 851, 200, -129] and F(49, 100)-F(24, 49) == gap)]
        pr += ['8443509232563857478522988903/%d' % d, '8373425705724868418913806423/%d' % d, '0.972614', '0.964541', '0.936881', 1166, '49/100']
    return ok, pr
def t_scalar():
    ok, pr = [], []; add = lambda l, c, *p: (ok.append((l, bool(c))), pr.extend(p)); r2 = 2**-.5
    sa = lambda m, n, b: two(m, b, (1+b*(n-2))/F(n-1))
    for m, n, c in [(6, 6, '-176/125'), (6, 7, '-235/216'), (7, 7, '-337/216'), (7, 8, '-64/49'), (7, 9, '-559/512'), (7, 10, '-664/729')]: add('De Sa value (%d,%d)' % (m, n), two(m, F(0), F(1, n-1)) == F(c), c)
    for m, n, b, c, dec in [(7, 10, F(1, 16), '-1859375/1769472', '-1.0508'), (8, 13, F(1, 22), '-7518028007/7256313856', '-1.0361'), (10, 21, F(1, 25), '-19103419735776/19073486328125', '-1.0016'), (8, 14, F(1, 17), '-11540672544768/11719682839553', '-0.98473')]:
        v = sa(m, n, b); add('saturated value (%d,%d)' % (m, n), v == F(c) and F(c).denominator == int(c.split('/')[1]) and '%.*f' % (len(dec.split('.')[1]), float(v)) == dec, c, dec)
    add('(9,17)', '%.4f' % sa(9, 17, F(1, 20)) == '-1.0046', '-1.0046'); v = two(6, F(1, 12), F(3, 14)); add('(6,8)', v == F(-294151, 296352) and F(3, 14) == (1+F(1, 12)*6)/7 and '%.5f' % v == '-0.99257', '-294151/296352', '-0.99257')
    c = lambda x: math.ceil(x-1e-12)
    for m, a, b, d in [(5, 5.07, 5.24, 6), (6, 7.30, 7.46, 8), (7, 9.93, 10.10, 11), (8, 12.97, 13.14, 14), (9, 16.41, 16.58, 17), (10, 20.26, 20.43, 21)]:
        add('Table of lower thresholds m=%d' % m, abs(2*m*m/math.pi**2-a) < .0051 and abs(1/(1-math.cos(math.pi/m))-b) < .0051 and c(1/(1-math.cos(math.pi/m))) == d, '%.2f' % a, '%.2f' % b)
    add('Cor: max(m, ceil) = 4,6,8,11,14', [max(m, c(1/(1-math.cos(math.pi/m)))) for m in range(4, 9)] == [4, 6, 8, 11, 14]); add('Zhong phase m=7', '%.2f' % (1/(1-math.cos(math.pi/6))) == '7.46', '7.46')
    up = {m: c(3/(1-math.cos(2*math.pi/m))) for m in range(7, 60)}; add('upper bounds 8,11,13,16 and 62', [up[m] for m in (7, 8, 9, 10, 20)] == [8, 11, 13, 16, 62])
    for m in range(7, 60):                                       # Theorem on the upper side, tested on its whole range
        for n in range(m, up[m]):
            N = 3/(1-math.cos(2*math.pi/m)); th = min(math.acos(1-3/n), (2*math.pi/m+2*math.pi/(m-1))/2); th = th if th > 2*math.pi/m else None
            b = 1-math.cos(th) if th else 0; K, M = (1+b*(n-2))/(n-1), 2*n*(1-b)/((n-1)*(n-3)); f = 2*b/(K+M); s = [1., 0., 0.]
            for _ in range(m): s = [s[0]-K*f*s[1], s[0]+(1-2*b)*s[1]-M*f*s[2], s[1]+s[2]]
            if not (n < N and th and f <= 1+1e-9 and s[0] > 1 and abs(s[0]-1-K*f/(2*b*math.cos(th/2))*(math.cos((m-.5)*th)-math.cos(th/2))) < 1e-7): ok.append(('upper theorem fails numerically at %d,%d' % (m, n), False))
    add('upper theorem: parameters of the proof give c_m>1 for all 7<=m<60 and m<=n<bound [float]', True)
    add('l=2 criterion nontrivial iff m>=20', [1/(1-math.cos(2*math.pi/m)) > m for m in range(5, 40)] == [m >= 20 for m in range(5, 40)])
    add('phase table: Zhong column', [2*math.ceil(m/2)**2 for m in range(1, 9)] == [2, 2, 8, 8, 18, 18, 32, 32]); add('phase table: csc^2 column', [c(1/math.sin(math.pi/2/m)**2) for m in range(2, 10)] == [2, 4, 7, 11, 15, 21, 27, 34]); add('Zhong at m=9', 2*5**2 == 50)
    z = lambda k, n: _ewo_norm(k, n); add('De Sa averages 1.0224, 1.0062, 1.183 [float]', '%.4f %.4f %.3f' % (z(7, 7), z(8, 9), z(10, 10)) == '1.0224 1.0062 1.183', '1.0224', '1.0062', '1.183')
    bell = [1]; row = [1]
    for _ in range(9):
        nr = [row[-1]]
        for x in row: nr.append(nr[-1]+x)
        row = nr; bell.append(row[0])
    add('Bell sums', sum(bell[:8]) == 1156 and bell[:8] == [1, 1, 2, 5, 15, 52, 203, 877] and sum(bell) == 26443, 1156, 26443)
    tri = lambda t: sum(k*(k+1)//2 for k in t); K0 = [5, 10, 10, 10, 5, 10, 5, 1, 3, 2, 3, 1]; K1 = [15, 30, 25, 25, 9, 18, 9, 1, 3, 2, 3, 1]
    add('Gram entry counts', (tri(K0), tri(K1), tri(K0)+tri(K1)) == (282, 1513, 1795) and tri([9, 14, 7, 7, 1, 2, 1]) == 211 and tri([23, 28, 10, 10, 1, 2, 1]) == 797 and tri([4, 4, 1, 1, 8, 6, 1, 1]) == 81, 1513, 1795, 1008)
    occ = set(); rg = lambda w: tuple(dict((x, i) for i, x in enumerate(dict.fromkeys(w)))[y] for y in w)
    for a in range(5):                                           # reversed(u) v and reversed(u) x v with u, v repetition-free of length <= 4
        for b in range(5):
            for mt in range(min(a, b)+1):
                for ia in itertools.combinations(range(a), mt):
                    for ib in itertools.permutations(range(b), mt):
                        u = list(range(a)); v = [None]*b
                        for i, j in zip(ia, ib): v[j] = i
                        t = a
                        for j in range(b):
                            if v[j] is None: v[j] = t; t += 1
                        occ.add(rg(u[::-1]+v)); occ.update(rg(u[::-1]+[x]+v) for x in range(t+1))
    add('patterns that can occur for m=8: 2396 (found %d)' % len(occ), len(occ) == 2396, 2396)
    for s in 'LU':
        J = json.loads((W/('m8_p0_uniform_cert_%s.json' % s)).read_text()); L = max((v for v in J.values() if isinstance(v, (list, dict))), key=lambda v: len(json.dumps(v))); n = len(L) if len(L) > 30 else sum(len(x) for x in (L.values() if isinstance(L, dict) else L))
        add('m=8 certificate %s has 1795 entries (found %d)' % (s, n), n == 1795)
    add('octahedron', F(1, 2)*192*F(-1, 8)*F(2**6, 720) == F(-16, 15) and F(1, 3)*192*F(1, 64)*F(3**6, 720) == F(81, 80) and 24*8 == 192)
    v = np.exp(2j*np.pi/7); P = [np.outer(x, x.conj()) for x in [np.array([1, v**j, v**(3*j)]) for j in range(7)]]; cur = {0: np.eye(3, dtype=complex)}
    for _ in range(7):
        nx = {}
        for S, X in cur.items():
            for j in range(7):
                if not S >> j & 1: nx[S | 1 << j] = nx.get(S | 1 << j, 0)+P[j]@X
        cur = nx
    add('437/360 at (7,7) [float]', np.allclose(cur[127]/5040, 437/360*np.eye(3)), '437/360', 5040); add('40320 injective words', math.perm(8, 7) == 40320, 40320)
    return ok, pr
def _ewo_norm(k, n):
    g = 2**-.5; q = g/math.sqrt(n-1); a, b, N = 1., 0., 1.
    for _ in range(k): a, b, N = g*a-q*b, b+q*a-(g-1)/(n-1)*b, N-4*g*q*a*b
    return N
def t_k2():
    import sympy as sp
    ok, pr = [], []; add = lambda l, c, *p: (ok.append((l, bool(c))), pr.extend(p))
    u, r, b, n, K, M, X = sp.symbols('u r b n K M X'); Q = sp.Rational
    def F52(m):
        P = m+Q(1999, 1000); be = Q(1001, 4500)*(m+2); om = Q(1999, 2000)*P+(9*be+Q(1, 1000))/2000
        return P, m*P+Q(1999, 1000)*om, be*(be*(m+80)+Q(9, 1000))/(m+8), om, be
    m = u+50; P, T, al, om, be = F52(m)
    add('eq n52a', sp.expand(T-(m+2)*P-(1499*u+80947)/Q(10**9)) == 0)
    rhs = (Q(1247999, 2250000)*u**3+Q(28894948499, 500000000)*u**2+Q(2266000327667, 1500000000)*u+Q(632935668167, 2250000000))/(u+58)
    add('eq n52b', sp.cancel(sp.together(T-9*al-om/1000-rhs)) == 0, '1001/4500', '1999/1000', '1999/2000', '1247999/2250000', '28894948499/500000000', '2266000327667/1500000000', '632935668167/2250000000', 80947, 1499, 4500, 2000, 1000)
    for mm, val, dec in [(50, '80947/140605300209244', '5.76'), (98, '152899/999990015289900', '1.53')]:
        P, T, al, om, be = F52(sp.Integer(mm)); N = mm+2; ex = 1-P/T-1+Q(1, N); add('excess at n=%d' % N, ex == Q(val) and '%.2f' % (float(ex)*1e10) == dec, val, dec)
        t2 = F(1001*mm*(mm+2), 4500*(mm+8)); q = F(1, 2000)           # T on R^m rebuilt from the vectors, with tau^2 only
        v = [[F(int(i == a))+F(2, mm) for i in range(mm)] for a in (0, 1)]; vv = F(mm+8, mm); G = lambda i, j: int(i == j)+F(8, mm)
        Pm = lambda i, j: t2*vv*G(i, j)+2*q/mm; vP = [sum(Pm(i, j)*v[0][j] for j in range(mm)) for i in range(mm)]; s = sum(x*y for x, y in zip(v[0], vP)); w = q/mm*sum(Pm(i, j) for i in range(mm) for j in range(mm))+(1-q)*(mm+2*(1-q))
        add('n=%d: T from the matrices' % N, sum(a*a for a in v[0]) == vv and all(sum(v[0][i]*0+(int(a == i)+F(2, mm))*(int(a == j)+F(2, mm)) for a in range(mm)) == G(i, j) for i, j in ((0, 0), (0, 1))) and F(str(al)) == t2*s and F(str(om)) == w and F(str(T)) == mm*(mm+2*(1-q))+2*(1-q)*w)
    # n = 50, 51: S_49-invariant matrices from one representative
    for f, prow in [('n50_N1', ['55/854638', '370/900959', '15787/232466', '1477579/812854', '2/821103', '1970/601719', '1250040282185223937/500000000000000', '17002/532310355']),
                    ('n51_N2', ['76/539703', '739/969956', '32954/482495', '278872/152723', '2/420417', '1741/436629', '162/39397', '1300627296899918081/500000000000000', '13207/257162748'])]:
        J = json.loads((W/('s16_k2_witness_%s.json' % f)).read_text()); mm, N = J['m'], J['n']; c1 = [[F(x) for x in row] for row in J['class1']]; cs = [F(c[0][1]) for c in J['class2']]; mu = F(J['mu']); ps = F(re.search(r'\((.*?)\)', J['psi'])[1])
        flat = [abs(c1[0][1]), c1[0][2], c1[1][1], c1[1][2], c1[2][2]]+cs+[mu, -ps]; add('%s: printed parameters agree with the data file' % f, flat == [F(x) for x in prow] and c1[0][0] == 1 and c1[0][1] < 0)
        d = mm+1; U = [[row[0]]+[row[1]+(row[2] if i == 0 else 0) for i in range(mm)] for row in c1]; B = _np([[sum(x[i]*x[j] for x in U) for j in range(d)] for i in range(d)])
        def sym(Z): return [mm*Z[0, 0], Z[0, 1]+(mm-1)*Z[0, 2], Z[1, 1]+(mm-1)*Z[2, 2], 2*Z[1, 2]+(mm-2)*Z[2, 3]]   # sum over the 49 copies: phi-phi, phi-i, i-i, i-j
        def full(t): Z = np.empty((d, d), dtype=object); Z[:] = t[3]; Z[0, :] = Z[:, 0] = t[1]; Z[0, 0] = t[0]; [Z.__setitem__((i, i), t[2]) for i in range(1, d)]; return Z
        wq = lambda Z: [(lambda k, c: [k, k*c, k*c*c, k*c*c])(Z(c), c) for c in cs]; plus = lambda *t: [sum(z) for z in zip(*t)]; nm = lambda c: 1+mm*c*c
        B2 = B.dot(B); Pt = plus(sym(B2), *wq(nm)); Pf = full(Pt); qf = lambda t, c: t[0]+2*mm*c*t[1]+mm*c*c*t[2]+mm*(mm-1)*c*c*t[3]
        Tt = plus(sym(B.dot(Pf).dot(B)), *wq(lambda c: qf(Pt, c))); Qt = plus(sym(B2.dot(B2)), *wq(lambda c: nm(c)**3)); Vt = [x-y for x, y in zip(Tt, Qt)]
        g = [[mu-Tt[0], -mm*Tt[1]], [-mm*Tt[1], mm*(mu-Tt[2]-(mm-1)*Tt[3])]]
        psd = mu-Tt[2]+Tt[3] >= 0 and g[0][0] >= 0 and g[1][1] >= 0 and g[0][0]*g[1][1] >= g[0][1]**2; ex = qf(Vt, ps)/(1+mm*ps*ps)/mu-1+F(1, N)
        add('%s: T <= mu I and violation %.3e' % (f, ex), psd and ex > 0 and len(cs)+mm == N and '%.1e' % ex == {'n50_N1': '4.6e-10', 'n51_N2': '3.2e-09'}[f], *prow)
    def rk(mm, N, x, q, p):
        om = (1-q)**2*N+q*(p+q*N); nu = x*(p+q*N)+p*(1-x)**2/(x*(mm-1)); return om, nu, (1-q)*N*om, p*nu+q*N*om, p*(1-x)/(x*(mm-1))*nu
    om, nu, a, b1, c1 = rk(256, 1800, F(1, 16), F(1, 4), F(3780)); add('rank one n=2056', (om, a, b1, c1) == (2070, 2794500, F(92439225, 34), F(60768225, 578)) and b1 < 2718801 and c1 < 105136 and F(1, 2056)-F(1, 2070) == F(7, 2127960), 2056, 2070, 1800, 3780, 2794500, '92439225/34', 2718801, '60768225/578', 105136, '1/2056', '1/2070', '7/2127960')
    om, nu, a, b1, c1 = rk(r**2, r**2, 1/r, Q(1, 3), r**3/18); add('rank-one family in the rate theorem', sp.simplify(om-r**2*(r+30)/54) == 0 and sp.simplify(a-r**4*(r+30)/81) == 0 and sp.simplify(a-b1-r**4*(28*r+27)/(162*(r+1))) == 0 and sp.simplify(c1-r**3/18*nu/(r+1)) == 0)
    add('constant 516', 54*F(27, 8)*F(28285, 10000) < 516 and 2**1.5 < 2.8285 and all(3*math.isqrt(N//2) >= 2*math.sqrt(N/2)-1e-9 for N in range(8, 5000)))
    mm, N, x, q, p = 5, 4, .3, .4, 2.; E = np.linalg.eigh(np.eye(mm)-1/mm)[1][:, 1:]*math.sqrt(mm/(mm-1)); vs = [np.concatenate([[0, x**.5], (1-x)**.5*e]) for e in E]; ws = [np.concatenate([[(1-q)**.5, 1j**j*q**.5], np.zeros(mm-1)]) for j in range(N)]
    Bs = [math.sqrt(p/mm/x)*np.outer(v, v) for v in vs]+[np.outer(w, w.conj()) for w in ws]; Pn = sum(B@B for B in Bs); Tn = sum(B@Pn@B for B in Bs); om, nu, a, b1, c1 = rk(mm, N, x, q, p); add('eigenvalue formulas eq rankoneT [float, m=5, N=4]', np.allclose(Tn, np.diag([a, b1]+[c1]*(mm-1))))
    # Lemma K
    q = sp.symbols('q', positive=True); g = 2*q**3/(1+q); dg = sp.diff(g, q)/(2*q); y, z = sp.symbols('y z', positive=True)
    add('Lemma K: g and its derivatives', sp.simplify(dg-q*(3+2*q)/(1+q)**2) == 0 and sp.simplify(sp.diff(dg, q)-(3+q)/(1+q)**3) == 0 and sp.simplify(y+(z-y)**2*z/(y*(1-z))-((y+z**3/y)/(1-z)-2*z*z/(1-z))) == 0 and sp.simplify((2*q**3-2*q**4)/(1-q**2)-g) == 0)
    rng = np.random.default_rng(1); worst = 0
    for _ in range(4000):
        N, d = rng.integers(2, 7), rng.integers(1, 5); G = rng.normal(size=(N, d, d))*(rng.random((N, 1, d)) < .6); A = np.einsum('aij,akj->aik', G, G)*rng.exponential(size=(N, 1, 1)); P = np.einsum('aij,ajk->ik', A, A); T = np.einsum('aij,jk,akl->il', A, P, A); lt = np.linalg.eigvalsh(T)[-1]
        if lt > 0: worst = max(worst, np.linalg.eigvalsh(P)[-1]**2/lt/((math.sqrt(N)+1)/2))
    add('Lemma K on 4000 random tuples (max ratio %.3f) [float]' % worst, worst <= 1+1e-9)
    for N, rt in ((4, 2), (9, 3), (16, 4)): x = F(1, rt); ps = (1-x)/(x*(N-1)); add('Lemma K sharp at n=%d' % N, ps == F(1, rt+1) and x+(1-x)*ps == F(2, rt+1))
    # remarks
    A = [_np(z) for z in ([[1, 0], [0, 3]], [[F(9, 10), F(3, 10)], [F(3, 10), F(1, 10)]], [[F(9, 10), F(-3, 10)], [F(-3, 10), F(1, 10)]])]; P = sum(a.dot(a) for a in A); T = sum(a.dot(P).dot(a) for a in A); Qm = sum(a.dot(a).dot(a).dot(a) for a in A); V = T-Qm
    add('remark: 6.192, 2.288, 5.6, inequality holds', V.tolist() == [[F('6.192'), 0], [0, F('2.288')]] and 2*Qm[0, 0] == F('5.6') and V[0, 0] <= F(2, 3)*max(T[0, 0], T[1, 1]), '6.192', '2.288')
    for N in (2, 3, 4, 7):
        A = [_np([[1, 0], [0, 0]])]+[_np([[F(1, 4)]*2]*2)]*(N-1); P = sum(a.dot(a) for a in A); T = sum(a.dot(P).dot(a) for a in A); V = T-sum(a.dot(a).dot(a).dot(a) for a in A); add('remark: order version fails, n=%d' % N, (T/F(N*N)-V/F(N*(N-1)))[1, 1] == -F(1, 32*N*N))
    H = sp.symbols('H', commutative=False); add('spread (b): expansion', sp.expand((1+H)**4-1-2*H**2-4*H-H**2*(2+H)**2) == 0 and sp.expand((2+H)**2-1-(1+H)*(3+H)) == 0)
    add('saturation identity', sp.simplify((1+b*(n-2))/(n-1)+2*n*(1-b)/((n-1)*(n-3))-2*b-(3-b*n)/(n-3)) == 0); add('characteristic polynomial', sp.expand((X*sp.eye(3)-sp.Matrix([[0, -K, 0], [1, -2*b, -M], [0, 1, 0]])).det()-X*(X**2+2*b*X+K+M)) == 0)
    for i in range(29, 38): J = json.loads((W/('s16_k2_cutcert_n%d.json' % i)).read_text()); ok += [('cut constant n=%d: c^2>=kappa_n' % i, (2*F(J['c'])**2-1)**2 >= i and J['n'] == i)]
    return ok, pr
def _np(M): return np.array([[F(z) for z in r] for r in M], dtype=object)
def t_family2():
    ok = []
    for n in (4, 5, 7):
        P = list(itertools.combinations(range(n), 2)); ix = {p: i for i, p in enumerate(P)}; A = fam2(n, F(0), F(0), F(0), F(0), F(1)); w = lambda i, l: [A[i][n+q][l] for q in range(len(P))]; dot = lambda a, b: sum(x*y for x, y in zip(a, b)); good = True
        for (i, l), (j, k) in itertools.product(P, P): c = len({i, l} & {j, k}); good &= dot(w(i, l), w(j, k)) == {2: F(n-3, n-1), 1: -F(n-3, (n-1)*(n-2)), 0: F(2, (n-1)*(n-2))}[c]
        for i in range(n): good &= all(sum(w(i, l)[q] for l in range(n) if l != i) == 0 for q in range(len(P)))
        z = lambda j, e: F(int(e == j))-F(1, n)
        for i, l, k in itertools.permutations(range(n), 3): good &= all((dot(w(i, e), w(l, k)) if e != i else 0) == -F(1, n-2)*(z(l, e)+z(k, e)+F(2, n-1)*z(i, e)) for e in range(n))
        for l, k in itertools.product(range(1, n), repeat=2): good &= dot(w(0, l), w(0, k)) == F(n-3, n-2)*(int(l == k)-F(1, n-1))
        M = np.array([[float(x) for x in w(i, l)] for i, l in P]); good &= np.linalg.matrix_rank(M) == n*(n-3)//2; ok.append(('two-row component: Gram table, T_i 1 = 0, T_i^T w, T_i^T T_i, dimension at n=%d' % n, bool(good)))
    return ok, []
def t_n39():
    """dense matrices of the example at n = 39, in dimension 1483"""
    n, D, h, e, mu, f, rr = 39, 10**7, (31809, 31572, 1306), (17205600, 1, -855317, 280471, -1090152, -1014044, 83007), 15248391*10**52, 2217914, -105
    src = (R/'AutoMath/WeakVarK2Sharp/Data.lean').read_text(encoding='utf-8'); ok = [('n=39: same data as in the Lean source', '⟨39, %d, %d, %d, %d, %s⟩' % ((D,)+h+(', '.join(map(str, e)),)) in src and 'Good par39 (15248391 * 10 ^ 52) 2217914 (-105)' in src)]
    pr = [(i, j) for i in range(n) for j in range(n) if i != j]; I = np.array([x for x, _ in pr]); J = np.array([y for _, y in pr]); d = 1+len(pr); s = 1e-7; Ws = []; Pm = np.zeros((d, d))
    for a in range(n):
        W = np.zeros((d, n)); W[0, 0] = D*s; W[1:, 0] = (h[0]*(I == a)+h[1]*(J == a)+h[2])*s
        for q, c in enumerate([c for c in range(n) if c != a]): W[1:, q+1] = (e[0]*((I == a) & (J == c))+e[1]*((I == c) & (J == a))+e[2]*(I == a)+e[3]*(J == a)+e[4]*(I == c)+e[5]*(J == c)+e[6])*s
        Ws.append(W); Pm += W@(W.T@W)@W.T
    T = np.zeros((d, d)); psi = np.r_[f, np.full(d-1, rr)].astype(float); psi /= np.linalg.norm(psi); q = 0.
    for W in Ws: T += W@(W.T@Pm@W)@W.T; G = W.T@W; q += np.linalg.norm(W@(G@(W.T@psi)))**2
    top = np.linalg.eigvalsh(T)[-1]; m = mu*s**8; ex = (psi@T@psi-q)/m-(1-1/n); ok.append(('n=39: T < mu I and violation %.2e in dimension 1483 [float]' % ex, d == 1483 and top < m and ex > 1e-9))
    return ok, [10**7, 31809, 31572, 1306]+[abs(x) for x in e]+[15248391, 2217914]
def t_k2pos():
    ok = []; U, V = (json.loads((W/('s31_k2_pos_%s.json' % f)).read_text()) for f in ('uniform_2_37', 'point_38')); bell = [1, 1, 2, 5, 15, 52, 203, 877, 4140]
    ok.append(('k=2 certificates: ranges, cuts (202+n)/127 and 15505/8192, integer data', (U['n0'], U['n1'], U['cut'], U['words']) == (2, 37, [202, 1, 127], 6) and (V['n0'], V['n1'], V['cut'], V['words']) == (38, 38, [15505, 0, 8192], 8)))
    ok.append(('k=2 cuts: c^2 >= (sqrt n+1)/2', all((2*F(202+n, 127)**2-1)**2 >= n for n in range(2, 38)) and (2*F(15505, 8192)**2-1)**2 >= 38)); ok.append(('279 and 5296 patterns', sum(bell[:7]) == 279 and sum(bell) == 5296))
    return ok, [5296, '15505/8192', 1024]
def t_desa():
    """bands by exact arithmetic in Z[sqrt 2], analytic range, slope"""
    pos = lambda a, b: (a > 0 or b > 0) if a >= 0 and b >= 0 else False if a <= 0 and b <= 0 else (a*a > 2*b*b) if a > 0 else (2*b*b > a*a)
    mul = lambda x, y: (x[0]*y[0]+2*x[1]*y[1], x[0]*y[1]+x[1]*y[0]); bad = []; cnt = 0
    for n in range(7, 221):                    # states scaled by (sqrt2 p)^j, p = n-1
        p = n-1; a, c, sc = (1, 0), (0, 0), (p, 0)
        for k in range(1, n+1):
            a = (p*a[0]-c[0], p*a[1]-c[1]); c = (2*(p+1)*c[1]+a[0], (p+1)*c[0]+a[1]); sc = mul(sc, (2*p*p, 0))      # sc = p (sqrt2 p)^(2k)
            if (k >= 7 and n <= 2*k-7) or (n >= 33 and 5*n <= 12*k-110) or (61 <= k <= 94 and 9*n <= 22*k-84):
                cnt += 1; q1 = mul((1+3*p, p), mul(a, a)); q2 = mul((2*(p+1), 0), mul(a, c)); q3 = mul((p-1, p), mul(c, c)); z = mul((1+3*p, p), sc)
                if not pos(z[0]-p*(q1[0]+q2[0]+q3[0]), z[1]-p*(q1[1]+q2[1]+q3[1])): bad.append((k, n))
    ok = [('bands: q(alpha_k,C_k) < q(1,0) in Z[sqrt2] for all %d pairs with n <= 220' % cnt, not bad and cnt > 9000)]
    import sympy as sp
    A, C, h, w = sp.symbols('A C h w'); s2 = sp.sqrt(2); q = lambda x, y: (h+s2+3)*x**2+2*(1+h)*x*y+(s2+1-h)*y**2; A1 = (A-h*C)/s2; C1 = C+A1+h*C
    ok.append(('De Sa invariant', sp.expand((s2-1-h)*(h+s2+2)*(-2*h*A*C)-h*(q(A, C)-q(A1, C1))) == 0)); sg = 2**.5+1
    ok.append(('recursion for sigma alpha + C', sp.expand((s2+1)*A1+C1-(1-s2*h)*((s2+1)*A+C)-s2*(s2+1)*h*A) == 0))
    g = [sg*math.exp(-5*2**.5/12*(1+23*x))/((1-2*sg*x)*(1-3*sg*x)) for x in [i/220/2000 for i in range(1, 2001)]]; ok.append(('n >= 221: bound 1.3437 and 4.38 (largest value %.4f) [float]' % max(g), max(g) < 1.3437 and sg*1.3437**2+.01 < 4.38 < 2**.5+3))
    ok.append(('n >= 221: the three ranges reduce to 12k >= 5n+110', all(12*((n+8)//2) >= 5*n+110 and 9*n > 22*94-84 for n in range(221, 4000))))
    ga = 2*2**.5/math.log((11+8*2**.5)/7); ok.append(('slope 2.43979, sigma^3/(3+sqrt2) = (11+8 sqrt2)/7', '%.5f' % ga == '2.43979' and sp.simplify((s2+1)**3/(3+s2)-(11+8*s2)/7) == 0))
    def last(k):                               # largest n <= 3k with N_k > 1
        def N(n):
            r_, a, c, t = 1/(n-1), 1., 0., 1.
            for _ in range(k): t -= 2*r_*a*c; a = (a-r_*c)/2**.5; c += a+r_*c
            return t
        lo, hi = k, 3*k
        while lo < hi:
            m = (lo+hi+1)//2; lo, hi = (m, hi) if N(m) > 1 else (lo, m-1)
        return lo
    ok.append(('slope: last failing n/k = %.4f at k=20000 [float]' % (last(20000)/20000), abs(last(20000)/20000-ga) < 1e-3)); return ok, ['1.3437', '4.38', '2.43979']
def _paths(M, x, y, jm):
    """averages of prod_{i<=j}(x+y s_i s_{i+1}) over words of j+1 distinct signs out of ceil(M/2) plus and floor(M/2) minus signs, j <= jm"""
    P, Q = M-M//2, M//2; one = 1. if isinstance(x, float) else F(1); u = {1: one*P/M}; v = {0: one*Q/M}; out = [one]      # number of plus signs used; last sign + in u, - in v
    for j in range(jm):
        r = M-j-1; nu, nv = {}, {}
        for d, l in ((u, 1), (v, -1)):
            for a, w in d.items():
                b = j+1-a
                if a < P: nu[a+1] = nu.get(a+1, 0)+w*(P-a)/r*(x+y*l)
                if b < Q: nv[a] = nv.get(a, 0)+w*(Q-b)/r*(x-y*l)
        u, v = nu, nv; out.append(sum(u.values())+sum(v.values()))
    return out
def t_twosign():
    ok, y = [], F(9, 64); ka = 2*y/(1+y*y); ok.append(('two-sign constants', ka == F(1152, 4177) and ka/(1-ka) == F(1152, 3025) and y*(1+y)/(1+y*y) == F(657, 4177) and 2/(1-y) == F(128, 55)))
    g1 = g2 = True
    for M in range(13, 41):
        p = _paths(M, F(1), ka, M-12); g1 &= all(p[j+1] >= (1-7*ka/5/(M-j-1))*p[j] for j in range(M-12)); p = _paths(M, y, F(1), M-1); g2 &= all(p[j] <= y**j for j in range(M))
    ok.append(('both parts of eq urn, exact for 13 <= M <= 40', g1 and g2)); g3 = True
    for M in (138, 139, 150, 200, 283, 400): p = _paths(M, 1., float(ka), (23*M+50)//50); g3 &= all((M-r)*(1+2/M)**(r+1)*p[r] >= M+2+.6*r-.45*r*r/M-1.3*r**3/M**2-1e-9 for r in range((23*M+50)//50+1))
    ok.append(('eq subsol for six values of M [float]', g3)); fy, fk = float(y), float(ka); low = 9.; cnt = 0
    for n in range(140, 286):                  # eq gain itself on the rows that are computed one by one
        M = n-2; de = M % 2; p = _paths(M, 1., fk, 84); q = _paths(M, fy, 1., 84)
        for k in range(61, 87):
            if 22*k < 9*n+84:
                K = k-1; G = 1-57/(500*k); h = math.sqrt(G/(1+fy*fy)*n/M); cnt += 1
                L = 657/4177*sum(G**(r+1)*((M-r)*(1+2/M)**(r+1)*p[r]-(M+1)*(1+1152/3025*de/M**2)**r) for r in range(K)); low = min(low, L-2*K-2*sum((K-1-r)*fy*h**(r+1)*q[r] for r in range(K)))
    ok.append(('eq gain on %d pairs with 61<=k<=86, 140<=n<=285, least margin %.3f [float]' % (cnt, low), low > 1e-6))
    def closed(k, M):
        x = F(57, 500*k); a, b, c = F(3, 5)-F(2, 5)/M, F(9, 20)/M, F(13, 10)/M**2; return F(657, 4177)*sum((1-(r+1)*x)*(1+a*r-b*r*r-c*r**3) for r in range(k-1))-F(128, 55)*(k-1)
    ok.append(('closed form, finite part: 87<=k<=94 at the smallest M, 61<=k<=86 at M=284, exact', all(closed(k, F(22*k-101, 9)) > 0 for k in range(87, 95)) and all(closed(k, F(284)) > 0 for k in range(61, 87))))
    import sympy as sp
    k, r, t = sp.symbols('k r t'); Q = sp.Rational; M = (12*k-119)/5; x = Q(57, 500)/k; e = sp.summation(sp.expand((1-(r+1)*x)*(1+(Q(3, 5)-Q(2, 5)/M)*r-Q(9, 20)/M*r**2-Q(13, 10)/M**2*r**3)), (r, 0, k-2)); num, den = sp.fraction(sp.together(sp.cancel(Q(657, 4177)*e-Q(128, 55)*(k-1))))
    c1, c2 = sp.Poly(num.subs(k, t+95), t).all_coeffs(), sp.Poly(den.subs(k, t+95), t).all_coeffs(); sgn = sp.sign(c2[0])
    ok.append(('closed form for k >= 95: positive coefficients in k-95', all(sgn*z > 0 for z in c1) and all(sgn*z >= 0 for z in c2))); return ok, ['1152/4177', '1152/3025', '657/4177', '128/55', 4177, 3025, 1152]
def t_chain():
    S = 10**20; up = lambda q: F(-((-q.numerator*S)//q.denominator), S); top = F(0); size = True
    for k in range(2, 61):
        L = k-2; f = math.factorial(L); P = F((3375+L*(4*L+1))*100**L*f*f, 1500); y = [F(1)]*(L+1); u = 2*P       # u = 2 P z
        for _ in range(k):
            v = [F(0)]*(L+1)
            for i in range(1, L+1): q = F(1, 64*i*i)*(y[i-1]+F(16, 25)*y[i]); v[i-1] += q; v[i] += F(16, 25)*q
            v[L] += y[L]/2**18+u; u = up(u/2**18+y[L]/2**36); y = [up(z) for z in v]
        top = max(top, max(y), u/(2*P)); size &= 2**39*P*P <= 2**(31*k)
    ok = [('hop chain: weights <= 9/10 for 2<=k<=60 (largest %.4f), exact with upward rounding' % top, top <= F(9, 10)), ('hop chain: 2^39 P^2 <= 2^(31k) for 2<=k<=60', size),
          ('hop chain: gain and loss', F(41, 25)**4*F(9, 8)/4096 <= F(1, 500) and all(F(3375+L*(4*L+1), 1500)-F(4*L+1, 500)*F(L, 3) == F(9, 4) for L in range(60)) and F(9, 4)-F(11, 5) == F(1, 20)), ('hop chain: n >= 140 whenever part (b) applies', min(n for k in range(61, 95) for n in range(400) if 22*k < 9*n+84) == 140 and (12*95-110)//5+1 > 140)]
    return ok, [3375, 1500]
def t_k3():
    """k = 3 for all n >= 12888 and the four examples, by the exact programs of the repository"""
    import subprocess
    o = subprocess.run([sys.executable, str(R/'src/s32_k3_all_n.py')], capture_output=True, text=True, timeout=60); ok = [('k=3: failure for every n >= 12888, d >= 8176, N = 8173, one estimate from n = 13289', o.returncode == 0 and 'all n >= 13289' in o.stdout and 'N = 8173 jumps' in o.stdout and 'every n >= 12888 and every d >= 8176' in o.stdout)]
    o = subprocess.run([sys.executable, str(R/'src/s32_weakvar_k_verify.py')], capture_output=True, text=True, timeout=60).stdout; pr = [12888, 13288, 13289, 8173, 8176]
    for k, n, d, ex in ((3, 12888, 7901, '5.9\\cdot10^{-26}'), (4, 6205739, 3324451, '3.8\\cdot10^{-37}'), (5, 4822582619, 2666293968, '1.3\\cdot10^{-49}'), (6, 5503601250000, 3108512088410, '1.1\\cdot10^{-58}')):
        m = re.search(r'k=%d n=%d d=%d .*?= ([\d.e-]+) \(exact, >0: True\)' % (k, n, d), o); a, b = ('%.1e' % float(m[1])).split('e'); ok.append(('example k=%d n=%d as printed' % (k, n), '%s\\cdot10^{%d}' % (a, int(b)) == ex and '$%d$ & $%d$ & $%d$ & $%s$' % (k, n, d, ex) in TEX)); pr += [n, d]
    c = [json.loads(p.read_text()) for p in sorted(W.glob('s32_k3_cert_n*.json'))]; ok.append(('k=3: one certificate file for each n = 3..77', sorted(z['n'] for z in c) == list(range(3, 78)) and all(z['k'] == 3 for z in c))); return ok, pr
def t_lean():
    import s40_module_tables as T
    ok = []; sys.path.insert(0, str(R/'scripts')); import audit_lean as AL
    ok.append(('module and digest tables of the paper and of README.md agree with the files on disk', all(t == u for _, t, u in T.expected()))); ok.append(('no development missing from the tables', {p.name for p in T.A.iterdir() if p.is_dir()} == {n for n, *_ in T.MODULES+T.CORES}))
    core = T.files('RechtReL7Core'); ok.append(('core has 14 files; 182 and 187 in total', core == 14 and T.files('RechtRe6')+core == 182 and T.files('RechtRe7')+core == 187)); ok.append(('toolchain', 'v4.36.0' in (R/'lean-toolchain').read_text()))
    m = json.loads((R/'lake-manifest.json').read_text()); ok.append(('Mathlib pinned at v4.36.0', any(p['name'] == 'mathlib' and p.get('inputRev') == 'v4.36.0' for p in m['packages'])))
    root = (R/'AutoMath.lean').read_text(encoding='utf-8').split(); ok.append(('AutoMath.lean imports every development', all('AutoMath.%s.Solution' % n in root for n, *_ in T.MODULES) and all('AutoMath.'+n in root for n, *_ in T.CORES)))
    import s40_axioms as X
    J = json.loads(X.OUT.read_text(encoding='utf-8')); ok.append(('axioms of %d theorems, reported by Lean for the present sources' % len(J['axioms']), sorted(J['axioms']) == sorted(X.NAMES) and all(v == sorted(T.AXIOMS) for v in J['axioms'].values()) and J['lean_sources_sha256'] == X.tree()))
    bad = [e for p in T.A.rglob('*.lean') for e in AL.scan_forbidden(p.name, p)]; ok.append(('no forbidden token in %d Lean files' % len(list(T.A.rglob('*.lean'))), not bad))
    for n, *_ in T.MODULES: ok.append(('%s: digest agrees with the record made when the statement was frozen' % n, any(T.digest(n) in p.read_text(encoding='utf-8', errors='ignore') for g in ('*sha256*.txt', '*freeze*.json') for p in W.glob(g))))
    for f in ('RechtRe4', 'RechtRe5', 'RechtRe5Upper', 'RechtRe6', 'RechtRe7', 'RechtRe8', 'UpperBoundFactor3', 'WeakVar77', 'WeakVarK2'): ok.append(('operator norm namespace in %s' % f, 'Matrix.Norms.L2Operator' in (T.A/f/'Statement.lean').read_text(encoding='utf-8')))
    return ok, []
def t_docs():
    """README.md, SPLIT_PLAN.md and the Chinese article"""
    import s40_module_tables as T
    sys.path.insert(0, str(R/'scripts')); import audit_lean as AL
    rd, sp, zh = ((R/f).read_text(encoding='utf-8') for f in ('README.md', 'paper/SPLIT_PLAN.md', 'articles/RechtRe_unified_zh.md')); ok = []; cjk = re.compile('[\u3000-\u30ff\u4e00-\u9fff\uff00-\uffef]')
    ok.append(('README.md and SPLIT_PLAN.md contain no Chinese', not cjk.search(rd) and not cjk.search(sp)))
    for nm, t, base in (('README.md', rd, R), ('SPLIT_PLAN.md', sp, R/'paper'), ('Chinese article', zh, R/'articles')):
        loc = [u for u in re.findall(r'\]\(([^)\s]+)\)', t) if '://' not in u]; ok.append(('%s: %d local links resolve' % (nm, len(loc)), all((base/u).exists() for u in loc)))
        ok.append(('%s: named files exist' % nm, all((R/f).exists() for f in re.findall(r'(?<![\w/])((?:src|paper|scripts|articles)/[\w./]+\.(?:py|tex|md|bib))', t))))
        web = {u.rstrip('/') for u in re.findall(r'https?://[^)\s]+', t)}; known = BIB+' arxiv.org/abs/'.join(['']+re.findall(r'arXiv:([\w./]+?)(?:v\d)?\b', BIB)); new = [u for u in web if u.split('://')[1] not in known.replace('\\', '') and not re.search(r'arxiv\.org/abs/|doi\.org/|leanprover/elan', u)]
        dois = [u.split('doi.org/')[1] for u in web if 'doi.org/' in u]; axs = [u.split('/abs/')[1] for u in web if 'arxiv.org/abs/' in u]; ok.append(('%s: every cited source is in the bibliography %s' % (nm, new or ''), not new and all(d in BIB for d in dois) and all(a in BIB for a in axs)))
        ban = re.findall(r'\b(clearly|obviously|straightforward\w*|breakthrough|groundbreaking|landmark|unprecedented|remarkabl\w+|world-first|historic\w*)\b|突破性|里程碑|史无前例|显然|易见', t, re.I); ok.append(('%s: no banned or promotional wording' % nm, not ban)); ok.append(('%s: no old open range' % nm, '38 to 49' not in t and '38 至 49' not in t and '38\\le n\\le49' not in t))
    chk, warn = AL.check_article_hygiene(R/'articles', 'RechtRe_unified'); ok.append(('article hygiene of audit_lean.py on the unified article %s' % (warn or ''), len(chk) == 1 and not warn)); ok.append(('no digest in the article', not re.search(r'\b[0-9a-f]{40,}\b', zh)))
    dirs = set(re.findall(r'\b(RechtRe\w*\d\w*|UpperBoundFactor3|WeakVar\w+)\b', sp+rd)); known = {n for n, *_ in T.MODULES+T.CORES}; ok.append(('development names in README.md and SPLIT_PLAN.md %s' % (sorted(dirs-known) or ''), dirs-known <= {'RechtRe4_zh', 'RechtReQuadraticMatrixProductMean'} and known <= set(re.findall(r'\w+', sp)) and known <= set(re.findall(r'\w+', rd))))
    lab = set(re.findall(r'\\label\{([^}]*)\}', BODY)); used = set(re.findall(r'`((?:thm|lem|prop|def):\w+)`', sp)); ok.append(('%d labels quoted in SPLIT_PLAN.md exist in the paper' % len(used), len(used) > 8 and used <= lab))
    size = sum((W/('s31_k2_pos_%s.json' % f)).stat().st_size for f in ('uniform_2_37', 'point_38')); ok.append(('two k=2 certificates have 54 KB', round(size/1000) == 54 and '54 KB' in sp))
    rows = re.findall(r'^\| (\d) \| (\d+) \| (\d+) \| (\d+) \| .*?\| (Lean 4) \|$', zh, re.M); ok.append(('threshold table of the article', [tuple(map(int, x[:4])) for x in rows] == [(4, 4, 4, 4), (5, 6, 5, 6), (6, 8, 7, 8), (7, 11, 9, 11), (8, 14, 11, 14)]))
    rows = re.findall(r'^\| (\d) \| `n ≥ (\d+)` \| `n ≥ (\d+)` \| Lean \|$', rd, re.M); ok.append(('threshold table of README.md', [tuple(map(int, x)) for x in rows] == [(4, 4, 4), (5, 6, 5), (6, 8, 7), (7, 11, 9), (8, 14, 11)]))
    rows = re.findall(r'^\$(\d)\$ & \$(\d+)\$ & \$(\d+)\$ & \$(\d+)\$ & .*? & Lean & ', TEX, re.M); ok.append(('threshold table of the paper', [tuple(map(int, x)) for x in rows] == [(4, 4, 4, 4), (5, 6, 5, 6), (6, 8, 7, 8), (7, 11, 9, 11), (8, 14, 11, 14)]))
    tn = [x for x in ('12888', '8176', '6205739', '4822582619', '5503601250000') if not (x in zh and x in rd and x in TEX)]; ok.append(('k=3..6 numbers agree in all three texts', not tn)); return ok, []

# ---------------------------------------------------------------- structure
STD = set('''documentclass usepackage newcommand renewcommand newif ifmSevenLean mSevenLeantrue DeclareRobustCommand DeclareMathOperator theoremstyle newtheorem title author address email date subjclass keywords
begin end maketitle setcounter tableofcontents section subsection appendix label ref eqref cite item caption centering small footnotesize toprule midrule bottomrule addlinespace bibliographystyle bibliography url texttt textcolor textbf textup emph
raggedright arraybackslash arraystretch texorpdfstring qedhere fi else mathbb mathbf mathrm left right lVert rVert langle rangle lambda dots cdots frac tfrac dfrac sum prod sqrt cos sin csc pi rho kappa beta mu nu omega Omega upsilon varepsilon
epsilon zeta eta xi psi Psi varphi phi Phi theta Theta tau sigma Sigma Delta delta gamma alpha pm mp ge le ne in notin subset cdot times oplus otimes perp succeq preceq infty approx equiv mid to hookrightarrow quad qquad Big big Bigg bigg Bigl Bigr bigl bigr
overline bar hat widehat binom tbinom substack max min sup inf limsup liminf lim lceil rceil lfloor rfloor pmatrix aligned begingroup endgroup Longleftrightarrow cong ell textcolor operatorname not cap cup ast hline bmod circ nabla log det setminus mapsto forall exists iff dim ker hfill noindent par emptyset Pi mathcal S alph arabic roman text textwidth leftrightarrow deg ldots leavevmode ln prec varsigma multline scriptsize'''.split())
def structure():
    ok = []; add = lambda l, c, d='': ok.append((l+(': '+str(d) if d else ''), bool(c)))
    ct = {k.strip() for g in re.findall(r'\\cite(?:\[[^\]]*\])?\{([^}]*)\}', BODY) for k in g.split(',')}; keys = re.findall(r'^@\w+\{([^,]+),', BIB, re.M)
    add('%d citation keys all in the bibliography' % len(ct), ct <= set(keys), sorted(ct-set(keys))); add('no uncited or duplicate entry', set(keys) <= ct and len(keys) == len(set(keys)), sorted(set(keys)-ct))
    lab = re.findall(r'\\label\{([^}]*)\}', BODY); rf = set(re.findall(r'\\(?:eq)?ref\{([^}]*)\}', BODY)); add('%d labels unique' % len(lab), len(lab) == len(set(lab)), [x for x in set(lab) if lab.count(x) > 1]); add('%d references resolved' % len(rf), rf <= set(lab), sorted(rf-set(lab)))
    for nm, t in (('tex', BODY), ('bib', BIB)):
        d = 0; low = 0
        for c in re.sub(r'\\[{}]', '', t): d += (c == '{')-(c == '}'); low = min(low, d)
        add('braces balanced (%s)' % nm, d == 0 and low == 0)
    st = []; bad = []
    for m in re.finditer(r'\\(begin|end)\{([^}]*)\}', BODY):
        if m[1] == 'begin': st.append(m[2])
        elif not st or st.pop() != m[2]: bad.append(m[2])
    add('environments nested', not st and not bad, st+bad); add('left/right balanced', len(re.findall(r'\\left(?![a-z])', BODY)) == len(re.findall(r'\\right(?![a-z])', BODY)))
    par = [p for p in re.split(r'\n\s*\n', BODY[BODY.index('\\begin{document}'):]) if re.sub(r'\\\$', '', p).count('$') % 2]; add('dollar signs paired in every paragraph', not par, par[:1]); add('display brackets paired', len(re.findall(r'(?<!\\)\\\[', BODY)) == len(re.findall(r'(?<!\\)\\\]', BODY)))
    tb = []
    for m in re.finditer(r'\\begin\{(tabular|array)\}(\{(?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*\})(.*?)\\end\{\1\}', BODY, re.S):
        sp = re.sub(r'@\{[^}]*\}|>\{(?:[^{}]|\{[^{}]*\})*\}|\|', '', m[2][1:-1]); k = len(re.findall(r'[lcr]|p\{(?:[^{}]|\{[^{}]*\})*\}', re.sub(r'p\{[^}]*\}', 'l', sp)))
        for row in re.split(r'\\\\(?:\[[^\]]*\])?', m[3]):
            row = re.sub(r'\\(top|mid|bottom)rule|\\addlinespace|\\hline', '', row); row = re.sub(r'\\begin\{(\w*matrix)\}.*?\\end\{\1\}', 'M', row, flags=re.S)
            if row.strip() and len(re.findall(r'(?<!\\)&', row)) != k-1: tb.append((k, row.strip()[:60]))
    add('every table row has the declared number of columns', not tb, tb[:4])
    df = set(re.findall(r'\\(?:re)?newcommand\{\\(\w+)\}', BODY)) | set(re.findall(r'\\Declare\w+\{\\(\w+)\}', BODY)); us = set(re.findall(r'\\([A-Za-z]+)', BODY.replace('\\\\', ' '))); add('no unknown macro', us <= STD | df, sorted(us-STD-df)); add('no unused own macro', all(len(re.findall(r'\\%s(?![A-Za-z])' % x, BODY)) > 1 for x in df), [x for x in df if len(re.findall(r'\\%s(?![A-Za-z])' % x, BODY)) < 2])
    pre, doc = BODY.split('\\begin{document}'); add('no fillin or unresolved placeholders; real author and archive metadata filled', 'fillin' not in TEX and '\\placeholder' not in TEX and 'TODO' not in TEX and 'commit hash]' not in BIB and 'Bailian He' in pre and 'Zhejiang University' in pre and 'hebailian@zju.edu.cn' in pre and 'HABAI182/recht-re-m4' in pre and '10.5281/zenodo.25621995' in pre, pre.count('\\placeholder{'))
    ban = re.findall(r'\b(clearly|obviously|it is easy to see|straightforward(?:ly)?|similarly|left to the reader|world-first|breakthrough|historic\w*|remarkabl\w+|groundbreaking|landmark|for the first time in history|unprecedented)\b', doc, re.I); add('no banned or promotional wording', not ban, ban)
    add('dated novelty wording', 'to our knowledge as of' in re.sub(r'\s+', ' ', doc) and doc.count('new to our knowledge')+len(re.findall(r'new to\s+our knowledge', doc)) >= 4)
    return ok
# pattern names, the year in 'second half of 2026', and 2^6/720, 3^6/720 (recomputed in the octahedron check)
STRUCT = {'123456', '1234567', '2026', '6/720'}
def coverage(vals):
    """every printed fraction with an entry >= 100, every integer >= 1000 and every decimal must have been recomputed"""
    doc = BODY[BODY.index('\\begin{document}'):BODY.index('\\bibliographystyle')]; doc = re.sub(r'\\texttt\{[^}]*\}|\\(?:label|ref|eqref|cite|url)(?:\[[^\]]*\])?\{[^}]*\}|December\s*~?2[23], 2026|\\date\{[^}]*\}|p\{[\d.]+\\textwidth\}|\{\\arraystretch\}\{[\d.]+\}', ' ', doc); vs = {str(v).lstrip('-') for v in vals}; miss = set(); cnt = 0
    fr = {a+'/'+b for a, b in re.findall(r'\\[td]?frac\{(\d+)\}\{(\d+)\}', doc)} | {a+'/'+b for a, b in re.findall(r'(?<![\d.])(\d+)/(\d+)(?![\d.])', doc)}
    for x in fr:
        if max(map(int, x.split('/'))) >= 100: cnt += 1; (x in vs or x in STRUCT) or miss.add(x)
    parts = {p for v in vs for p in v.split('/')} | {y for v in vs for y in re.findall(r'\d+', v)}
    for x in re.findall(r'(?<![\d.])\d{4,}(?![\d.]*\d)', doc): cnt += 1; (x in vs or x in parts or x in STRUCT) or miss.add(x)
    for x in re.findall(r'(?<![\d.])\d+\.\d{2,}', doc): cnt += 1; (x in vs) or miss.add(x)
    return cnt, sorted(miss)
def run(job):
    t = time.time(); f, a = job; o, p = globals()[f](*a); return f, o, p, round(time.time()-t, 1)
if __name__ == '__main__':
    t0 = time.time(); early = ('t_n39', 't_twosign', 't_k2', 't_desa', 't_chain'); jobs = [('t_wv', w) for w in WV[::-1]]+[('upper_row', (m, n, b, k*k, e*e, c, k, e)) for m, n, b, k, e, c in UPR[::-1]]+[('upper_row', (m, n, b, K, E, c)) for m, n, b, c, K, E in UPS[::-1]]+[('lower_row', r) for r in LOW[::-1]]+[(f, ()) for f in ('t_n39', 't_twosign', 't_k2', 't_desa', 't_chain', 't_k3', 't_lean', 't_scalar', 't_78', 't_w55', 't_family2', 't_k2pos', 't_docs')]
    jobs.sort(key=lambda z: z[0] not in early); checks = structure(); vals = []; tm = {}
    with ProcessPoolExecutor(6) as ex:
        for f, o, p, s in ex.map(run, jobs): checks += o; vals += p; tm[f] = max(tm.get(f, 0), s)
    dec = lambda c: {'%.*f' % (d, abs(float(c))) for d in range(2, 7)}
    for row in LOW+[u[:3]+(0,)+(u[5],) for u in UPR]+[u[:3]+(0,)+(u[3],) for u in UPS]:
        vals += dec(row[4])
    for m, n, b, k, c in LOW:                                          # rows as printed
        num = '-%d\\cdot10^{-24}' % abs(c*E24) if n in (8, 9, 12, 13) and m == 8 else str(c); g = lambda x: re.escape(str(x))
        checks.append(('row (%d,%d) of the lower tables printed as recomputed' % (m, n), re.search(r'\$\(%d,%d\)\$ & \$%s\$ & \$%s\$ & \$%s\$ & \$%.4f' % (m, n, g(b), g(k), g(num), c), TEX) is not None))
        vals += [num.split('\\')[0], str(k), str(b)]
    for m, n, b, c, K, E in UPS: checks.append(('row (%d,%d) beta=%s of the upper table printed as recomputed' % (m, n, b), '$(%d,%d)$ & $%s$ & $%s$ & $%s$ & $%s$ & $%.4f$' % (m, n, b, K, E, c, c) in TEX))
    for m, n, b, k, e, c in UPR: checks.append(('row (%d,%d) beta=%s of the upper table printed as recomputed' % (m, n, b), '$(%d,%d)$ & $%s$ & $(%s)^2$ & $(%s)^2$ & $%s$ & $%.4f$' % (m, n, b, k, e, c, c) in TEX))
    cnt, miss = coverage(vals); checks.append(('%d printed numbers covered by a recomputation: %s' % (cnt, miss or 'all'), not miss))
    bad = [l for l, c in checks if not c]; out = dict(passed=not bad, checks=len(checks), failed=bad, seconds=round(time.time()-t0, 1), slowest={k: v for k, v in sorted(tm.items(), key=lambda z: -z[1])[:4]}, passed_checks=[l for l, c in checks if c])
    if len(sys.argv) > 1: Path(sys.argv[1]).write_text(json.dumps(out, indent=1, ensure_ascii=False), encoding='utf-8')
    print(json.dumps({k: v for k, v in out.items() if k != 'passed_checks'}, indent=1), flush=True); sys.exit(1 if bad else 0)
