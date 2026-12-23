"""Exact check of the two certificates for ||E_wo|| <= ||E_wr||, k = 2, 2 <= n <= 38.  Standard library only (numpy only for the dense checks, optional).
 Notation: A_1..A_n >= 0, P = sum A_i^2, T = sum_ij A_j A_i A_i A_j, W = the same sum over i != j; normalisation ||T|| <= n^2.  Claim: W <= n(n-1).
 Identity, for every integer n of the range:
   Q (n(n-1) - W) = sum_(u,v) S(u,v) u*v + sum_k sum_(u,v) A(k;u,v) u*A_k v + sum_(u,v) T(u,v) u*(n^2-T)v + sum_(u,v) P(u,v) u*((a+bn)n - kP)v
 Every kernel is a sum over families: sum_ij M[i,j] <f_i(u), f_j(v)>, where f_i(u) is a vector indexed by frames ((x_1,y_1),..,(x_c,y_c)) of distinct unmarked letters
 with the value sum_terms coef * prod_t ([u at position t = x_t] - [.. = y_t]).  So M >= 0 suffices.  Lemma K: ||T|| <= n^2 gives ||P|| <= c n if (2c^2-1)^2 >= n, 2c^2 >= 1.
 usage: python s31_k2_pos_verify.py [--no-dense]      exit code 0 = every check passed"""
import json, os, sys, time, itertools, random, copy
from fractions import Fraction
WS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'workspace'); FILES = ['s31_k2_pos_uniform_2_37.json', 's31_k2_pos_point_38.json']
class Bad(Exception): pass
def need(c, *msg):
    if not c: raise Bad(' '.join(map(str, msg)))
def poly(p, x):
    r = 0
    for a in reversed(p): r = r*x+a
    return r
def falling(a, k):
    r = 1
    for i in range(k): r *= a-i
    return r
def pattern(w, marks=0):
    d = {i: i for i in range(marks)}
    return tuple(d.setdefault(x, len(d)) for x in w)
def strings(L):
    out = [()]
    for _ in range(L): out = [w+(x,) for w in out for x in range((max(w) if w else -1)+2)]
    return out
def inner(X, Y, N):
    """<prod_t (e_(x_t)-e_(y_t)) at X, the same at Y> over frames in N unmarked letters: closed formula"""
    q = 0; c = len(X)
    for i in range(c):
        if X[i] in Y[:i]+Y[i+1:]: return 0
        q += X[i] != Y[i]
    return (-1)**q*2**c*falling(N-c-q, c-q)
def inner_brute(X, Y, N):
    s = 0; c = len(X)
    for p in itertools.permutations(range(N), 2*c):
        v = 1
        for t in range(c): v *= ((X[t] == p[2*t])-(X[t] == p[2*t+1]))*((Y[t] == p[2*t])-(Y[t] == p[2*t+1]))
        s += v
    return s
class Cert:
    def __init__(self, d):
        self.d = d; self.n0, self.n1 = d['n0'], d['n1']; self.F = d['families']; self.memo = {}
        def ints(x): return all(map(ints, x)) if isinstance(x, list) else all(map(ints, x.values())) if isinstance(x, dict) else type(x) in (int, bool, str)
        need(ints(d), 'non-integer entry'); self.len = {k: max([len(f['pat']) for F in self.F if F['kind'] == k for f in F['feats']], default=-1) for k in ('S0', 'Ak', 'T', 'P')}
        L = self.len; need(d['words'] >= max(2*L['S0'], 2*L['Ak']+1, 2*L['T']+4, 2*L['P']+2), 'word length')
        for F in self.F:
            h, c, k = F['marks'], F['c'], F['kernel']; need(h == {'S0': h if F['summed'] else 0, 'Ak': 1, 'T': 0, 'P': 0}[F['kind']] and (h == 0 or F['summed'] or F['kind'] == 'Ak'), 'marks'); need(not k or c == 0, 'kernel')
            for f in F['feats']:
                p = f['pat']; need(tuple(p) == pattern(p, h), 'pattern'); need(not F['summed'] or set(range(h)) <= set(p), 'marks missing in', p)
                for x, pos in f['terms']: z = [p[i] for i in pos]; need(len(z) == c == len(set(z)) and all(y >= h for y in z), 'term')
            m = len(F['w']); need(m == len(F['feats'])-k and all(w >= 0 for w in F['w']) and len(F['T']) == len(F['B']), 'shape')
            F['full'] = [[[A[max(i, j)][min(i, j)] for j in range(m)] for i in range(m)] for A in F['B']]; F['by'] = {}
            for i, f in enumerate(F['feats']): F['by'].setdefault(tuple(f['pat']), []).append(i)
    def positivity(self):
        """T^t B T is diagonally dominant with nonnegative diagonal, T lower triangular with positive diagonal: B >= 0"""
        k = 0; z = 0
        for F in self.F:
            for B, T in zip(F['full'], F['T']):
                m = len(B); need(len(T) == m and all(len(r) == i+1 and r[i] > 0 for i, r in enumerate(T)), 'triangular'); BT = [[sum(B[i][x]*T[x][j] for x in range(j, m)) for j in range(m)] for i in range(m)]
                for i in range(m): r = [sum(T[x][i]*BT[x][j] for x in range(i, m)) for j in range(m)]; need(sum(map(abs, r)) <= 2*r[i], 'dominance', F['kind'], F['shape'], i); z += r[i] == 0
                k += 1
        return k, z
    def at(self, n):
        """values at n: matrices with the row of the empty frame added, all sign conditions"""
        need(self.n0 <= n <= self.n1, 'n outside the range'); a, b, k = self.d['cut']; c = a+b*n; need(k > 0 and c > 0 and 2*c*c >= k*k and (2*c*c-k*k)**2 >= n*k**4, 'Lemma K cut'); self.n = n; self.Q = self.d['q']*n**self.d['S']; need(self.Q > 0, 'Q'); self.M = []; self.memo = {}
        for F in self.F:
            E = poly(F['E'], n); need(E >= 0, 'scalar factor'); g = len(F['B'])-1; w = F['w']; m = len(w); c = [(self.n1-n)**(g-r)*(n-self.n0)**r for r in range(g+1)]; need(all(x >= 0 for x in c), 'Bernstein weights')
            M = [[E*n**(w[i]+w[j])*sum(c[r]*F['full'][r][i][j] for r in range(g+1)) for j in range(m)] for i in range(m)]
            if F['kernel']:              # congruence with (-y | 1): y = numbers of placements of the unmarked letters
                y = [falling(n-F['marks'], len(set(f['pat']))-F['marks'] if F['marks'] and F['summed'] else len({x for x in f['pat'] if x >= F['marks']})) for f in F['feats']]; need(y[0] == 1, 'kernel vector'); y = y[1:]
                r = [-sum(M[i][j]*y[i] for i in range(m)) for j in range(m)]; M = [[-sum(r[j]*y[j] for j in range(m))]+r]+[[r[i]]+M[i] for i in range(m)]
            self.M.append(M)
        return self
    def fam(self, F, M, u, v):           # u, v: labels, marks first
        h = F['marks']; I = F['by'].get(pattern(u, h)); J = F['by'].get(pattern(v, h)); s = 0
        if I and J:
            for i in I:
                for j in J:
                    if M[i][j]: s += M[i][j]*sum(x*y*inner([u[t] for t in p], [v[t] for t in q], self.n-h) for x, p in F['feats'][i]['terms'] for y, q in F['feats'][j]['terms'])
        return s
    def K(self, kind, u, v, mark=None):
        J = pattern(u+v) if mark is None else pattern((mark,)+u+v); key = (kind, len(u), J)
        if key not in self.memo:
            if mark is not None: J = J[1:]
            u, v = J[:len(u)], J[len(u):]; s = 0
            for F, M in zip(self.F, self.M):
                if F['kind'] != kind: continue
                if not F['summed']: s += self.fam(F, M, u, v); continue
                for t in itertools.permutations(sorted(set(u)), F['marks']):
                    d = {x: i for i, x in enumerate(t)}; W = tuple(d.setdefault(x, len(d)) for x in u+v); s += self.fam(F, M, W[:len(u)], W[len(u):])
            self.memo[key] = s
        return self.memo[key]
    def coef(self, w):
        n = self.n; a, b, k = self.d['cut']; s = 0
        for i in range(len(w)+1):
            u, r = w[:i][::-1], w[i:]; L = len(r); m = self.len
            if i <= m['S0'] and L <= m['S0']: s += self.K('S0', u, r)
            if L and i <= m['Ak'] and L-1 <= m['Ak']: s += self.K('Ak', u, r[1:], r[0])
            if i <= m['T']:
                if L <= m['T']: s += n*n*self.K('T', u, r)
                if L >= 4 and r[0] == r[3] and r[1] == r[2] and L-4 <= m['T']: s -= self.K('T', u, r[4:])
            if i <= m['P']:
                if L <= m['P']: s += (a+b*n)*n*self.K('P', u, r)
                if L >= 2 and r[0] == r[1] and L-2 <= m['P']: s -= k*self.K('P', u, r[2:])
        return s
    def identity(self):
        c = 0
        for l in range(self.d['words']+1):
            for w in strings(l): t = self.Q*self.n*(self.n-1) if w == () else -self.Q if w == (0, 1, 1, 0) else 0; r = self.coef(w)-t; need(r == 0, 'residual', r, 'at word', w, 'n', self.n); c += 1
        return c
def load(f): return json.load(open(os.path.join(WS, f)))
def rejected(f):
    try: f(); return False
    except Bad as e: return str(e)[:90]
def dense(C, n, m, d, np, rng):
    """n matrices, m of them nonzero, scaled to ||T|| = n^2: both sides of the identity, all kernels restricted to words in the m letters"""
    C.at(n); A = []
    for _ in range(m): X = rng.standard_normal((d, d)); A.append(X@X.T)
    T = lambda A: sum(b@a@a@b for a in A for b in A); s = np.linalg.eigvalsh(T(A))[-1]; A = [a*(n*n/s)**.25 for a in A]; P = sum(a@a for a in A); T_ = T(A); W = T_-sum(a@a@a@a for a in A); I = np.eye(d); a, b, k = C.d['cut']; XP = (a+b*n)*n*I-k*P; Q = float(C.Q); rhs = np.zeros((d, d)); low = 0.
    mid = [('S0', None, I), ('T', None, n*n*I-T_), ('P', None, XP)]+[('Ak', i, A[i]) for i in range(m)]
    for kind, mark, X in mid:
        ws = [w for l in range(C.len[kind]+1) for w in itertools.product(range(m), repeat=l)]; V = []
        for w in ws:
            R = I
            for x in w: R = R@A[x]
            V.append(R)
        V = np.array(V); K = np.array([[C.K(kind, u, v, mark)/Q if True else 0 for v in ws] for u in ws], dtype=float); D = np.sqrt(np.maximum(np.diag(K), 1e-300)); D[np.diag(K) <= 0] = 1.; low = min(low, np.linalg.eigvalsh(K/D[:, None]/D)[0]); rhs += np.einsum('uba,uv,bc,vcd->ad', V, K, X, V, optimize=True)
    err = np.abs(rhs-(n*(n-1)*I-W)).max()/(n*n); return err, low, np.linalg.eigvalsh(XP)[0]/k, 1-np.linalg.eigvalsh(W)[-1]/(n*(n-1))
if __name__ == '__main__':
    t0 = time.time(); fail = 0
    def rep(ok, *m):
        global fail
        fail += not ok; print('PASS' if ok else 'FAIL', *m, '[%.0fs]' % (time.time()-t0), flush=True)
    bad = [(X, Y, N) for c, NN in ((0, (3,)), (1, (1, 2, 4)), (2, (4, 5, 6)), (3, (6, 7))) for N in NN for X in [tuple(range(c))] for Y in itertools.permutations(range(N), c) if inner(X, Y, N) != inner_brute(X, Y, N)]; rep(not bad, 'closed formula for the frame products against enumeration', bad[:2])
    Cs = []; cover = {}
    for f in FILES:
        C = Cert(load(f)); Cs.append(C); k, z = C.positivity(); rep(True, f, 'families', len(C.F), 'matrices', k, 'largest', max(len(F['w']) for F in C.F), 'zero rows', z, ': integer diagonal dominance')
        for n in range(C.n0, C.n1+1): cover[n] = C.at(n).identity()
        rep(True, f, 'n = %d..%d' % (C.n0, C.n1), ': zero residual on', cover[C.n1], 'word patterns (length <= %d) for every n;' % C.d['words'], 'Lemma K cut c(n) = (%d+%dn)/%d' % tuple(C.d['cut']))
    rep(sorted(cover) == list(range(2, 39)), 'covered', min(cover), '..', max(cover))
    # negative controls
    U, P = FILES; r = [rejected(lambda: Cs[0].at(38)), rejected(lambda: Cs[1].at(39))]; rep(all(r), 'range:', r)
    d = load(P); d['n1'] = d['n0'] = 39; r = rejected(lambda: Cert(d).at(39)); rep(r, 'n = 39 with the cut of n = 38:', r)
    d['cut'] = [15592, 0, 8192]; X = Cert(d); X.at(39); r = rejected(X.identity); rep(r, 'n = 39 with a correct cut:', r)
    d = load(U); d['n1'] = 38; r = rejected(lambda: Cert(d).at(38)); rep(r, 'uniform certificate at n = 38:', r)
    rnd = random.Random(1); cnt = 0
    for f in FILES:
        for _ in range(12):
            d = load(f); F = rnd.choice(d['families']); r = rnd.randrange(len(F['B'])); i = rnd.randrange(len(F['w'])); j = rnd.randrange(i+1); F['B'][r][i][j] += rnd.choice((-1, 1)); X = Cert(d); ns = [d['n0']+1 if d['n1'] > d['n0'] else d['n0']]; cnt += bool(rejected(lambda: [X.at(n).identity() for n in ns]))
    rep(cnt == 24, 'entries of B changed by 1: rejected', cnt, 'of 24')
    c2 = 0
    for f in FILES:
        for q in range(4): d = load(f); F = max(d['families'], key=lambda F: len(F['w'])); B = F['B'][-1]; i = q; B[i][i] = -B[i][i]; c2 += bool(rejected(Cert(d).positivity))
    rep(c2 == 8, 'negative diagonal entries: rejected', c2, 'of 8'); d = load(P); d['cut'][0] -= 1; r = rejected(lambda: Cert(d).at(38)); rep(r, 'cut lowered by one unit:', r)
    if '--no-dense' not in sys.argv:
        for v in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'): os.environ.setdefault(v, '2')
        try: import numpy as np
        except ImportError: np = None; print('numpy missing: dense checks skipped')
        if np:
            rng = np.random.default_rng(5)
            for n, m, dd in ((3, 3, 4), (10, 5, 4), (28, 5, 4), (38, 4, 4)):
                e, low, xp, gap = dense(Cs[n > 37], n, m, dd, np, rng); rep(e < 1e-6 and low > -1e-9 and xp > 0 and gap >= 0, 'dense n = %d, %d nonzero matrices of size %d: identity error %.1e, lowest scaled kernel eigenvalue %.1e, cn - ||P|| = %.2f, 1 - ||W||/n(n-1) = %.3f' % (n, m, dd, e, low, xp, gap))
                A = rng.standard_normal((n, 6, 2)); A = np.einsum('iab,icb->iac', A, A); P_ = np.einsum('iab,ibc->ac', A, A); T_ = np.einsum('iab,bc,icd->ad', A, P_, A); s = np.linalg.eigvalsh(T_)[-1]; W_ = T_-np.einsum('iab,ibc,icd,ide->ae', A, A, A, A, optimize=True); rep(np.linalg.eigvalsh(W_)[-1]/(n*(n-1)) <= s/n**2, 'dense n = %d, all matrices nonzero: ratio %.4f' % (n, np.linalg.eigvalsh(W_)[-1]/(n*(n-1))/(s/n**2)))
    print('RESULT', 'PASS' if not fail else 'FAIL', fail); sys.exit(1 if fail else 0)
