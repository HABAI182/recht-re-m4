"""Step 31: frame form of the k = 2 certificate (n = number of matrices, T <= n^2, P <= c n, words in the A_i):
   Q (n(n-1) - W) = sum K0(u,v) u*v + sum_k KA(u,v;k) u*A_k v + sum KT(u,v) u*(n^2-T)v + sum KP(u,v) u*(c n-P)v,
   K_f(u,v) = sum_F sum_ij M_F[i,j] G_F[i,j](u,v;n),  G = sum over frames of the product of two features (the function Egram of RechtReL7Core).
 The unknowns are the matrices M_F, not the kernels.  M_F[i,j](n) = n^(q_f-l_i-l_j) sum_r C(d,r) (n1-n)^(d-r) (n-n0)^r A_(F,r)[i,j], l = number of unmarked
 letters, A_(F,r) >= 0: then M_F(n) >= 0 for n0 <= n <= n1.  For the shape (n) of S0, Ak, P the row of the empty word is fixed by the kernel vector y_i = (n-h)_(l_i).
 This file: features, Gram polynomials, word patterns and the linear system."""
import itertools, functools
from math import comb
from fractions import Fraction as Fr
FAM = ('S0', 'Ak', 'T', 'P'); MARK = {'S0': 0, 'Ak': 1, 'T': 0, 'P': 0}; EXP = {'S0': 2, 'Ak': 1, 'T': 0, 'P': 1}
# ---- polynomials in n: tuples, constant term first
def padd(p, q):
    if len(p) < len(q): p, q = q, p
    return tuple(a+(q[i] if i < len(q) else 0) for i, a in enumerate(p))
def pscale(p, c): return tuple(c*a for a in p)
def pmul(p, q):
    if not p or not q: return ()
    r = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q): r[i+j] += a*b
    return tuple(r)
def ppow(p, k):
    r = (1,)
    for _ in range(k): r = pmul(r, p)
    return r
def pev(p, x):
    r = 0
    for a in reversed(p): r = r*x+a
    return r
def ffact(a, k):                      # (n+a)(n+a-1)...(n+a-k+1)
    r = (1,)
    for i in range(k): r = pmul(r, (a-i, 1))
    return r
# ---- patterns
def canon(w, h):                      # labels; label 0 is the marked letter if h = 1
    d = {0: 0} if h else {}
    return tuple(d.setdefault(x, len(d)) for x in w)
def rgs(L, h=0):
    out = [((), h)]
    for _ in range(L): out = [(w+(x,), max(k, x+1)) for w, k in out for x in range(k+1)]
    return [w for w, _ in out]
def lets(p, h): return sorted({x for x in p if x >= h})
SHAPES = {0: [()], 1: [(1,)], 2: [(2,), (1, 1)], 3: [(3,), (2, 1), (1, 1, 1)], 4: [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]}
def sgn(p): return (-1)**sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1, len(p)))
def rank(rows):
    rows = [list(map(Fr, r)) for r in rows]; k = 0
    for c in range(len(rows[0]) if rows else 0):
        i = next((i for i in range(k, len(rows)) if rows[i][c]), None)
        if i is None: continue
        rows[k], rows[i] = rows[i], rows[k]
        for i in range(k+1, len(rows)):
            if rows[i][c]: f = rows[i][c]/rows[k][c]; rows[i] = [a-f*b for a, b in zip(rows[i], rows[k])]
        k += 1
    return k
@functools.lru_cache(None)
def young(mu):
    """combinations sum_s a_s * (letter list permuted by s): a basis of  g e_mu  resp. e_mu g, chosen so that frames see one copy of the irreducible"""
    c = sum(mu); S = list(itertools.permutations(range(c)))
    if c == 0: return [{(): 1}]
    if mu == (2, 1): return [dict(zip([(0,1,2),(0,2,1),(1,0,2),(2,0,1),(1,2,0),(2,1,0)], v)) for v in ((2,1,-2,-1,-1,1), (1,2,-1,-2,1,-1))]      # as in RechtReL7Core.Features
    rows, i = [], 0
    for r in mu: rows.append(list(range(i, i+r))); i += r
    cols = [[r[j] for r in rows if j < len(r)] for j in range(mu[0])]; st = lambda s, B: all({s[x] for x in b} == set(b) for b in B)
    e = {}
    for a in S:
        if st(a, rows):
            for b in S:
                if st(b, cols): k = tuple(b[a[x]] for x in range(c)); e[k] = e.get(k, 0)+sgn(b)
    out = []
    for g in S:                        # position list i -> g(s(i)): the frame index i is acted on from the right by e, the letters from the left by g
        v = {}
        for s, x in e.items(): k = tuple(g[s[i]] for i in range(c)); v[k] = v.get(k, 0)+x
        v = {k: x for k, x in v.items() if x}
        if rank([[u.get(s, 0) for s in S] for u in out+[v]]) > len(out): out.append(v)
    return out
def feats(pats, c, mu, h):
    """(pattern, [(coef, positions)])"""
    out = []
    for p in pats:
        for sub in itertools.combinations(lets(p, h), c):
            for a in young(mu): out.append((p, tuple((x, tuple(p.index(sub[i]) for i in s)) for s, x in sorted(a.items()))))
    return out
def gramq(X, Y):
    q = 0
    for i, (x, y) in enumerate(zip(X, Y)):
        if x in Y[i+1:] or y in X[i+1:]: return None
        q += x != y
    return q
@functools.lru_cache(None)
def gpoly(c, q, h): return pscale(ffact(-h-c-q, c-q), (-1)**q*2**c)
def egram(f, g, u, v, h):             # u, v: words (joint labels) with the patterns of f, g
    d = {}
    for a, s in f[1]:
        X = [u[i] for i in s]
        for b, t in g[1]:
            q = gramq(X, [v[i] for i in t])
            if q is not None: d[q] = d.get(q, 0)+a*b
    r = (); c = len(f[1][0][1])
    for q, x in d.items():
        if x: r = padd(r, pscale(gpoly(c, q, h), x))
    return r
class Model:
    def __init__(self, words, drop=(), marks=()):
        """words: family -> list of patterns (with labels, marked letter 0 for Ak); drop: set of (family, shape)"""
        self.words = words; self.blocks = []
        for f in FAM:
            if f not in words: continue
            h = MARK[f]
            for c in range(0, max(len(lets(p, h)) for p in words[f])+1):
                for mu in SHAPES[c]:
                    F = feats(words[f], c, mu, h)
                    if F and (f, mu) not in drop: self.blocks.append(dict(f=f, c=c, mu=mu, h=h, F=F, l=[len(lets(p, h)) for p, _ in F], ker=c == 0 and f != 'T'))
        # marks: extra families of S0 (h, c, mu, patterns) with h marked letters, summed over all ordered h-tuples of distinct letters; every pattern contains all marks
        for h, c, mu, pats in marks:
            F = feats(pats, c, mu, h); assert all(set(range(h)) <= set(p) for p in pats); self.blocks.append(dict(f='S0', c=c, mu=mu, h=h, F=F, l=[len(set(p)) for p, _ in F], ker=c == 0, sum=True)); assert c or len(F[0][0]) == h
        for b in self.blocks:
            b.setdefault('sum', False); b['e'] = EXP[b['f']]+(b['h'] if b['sum'] else 0); b['fr'] = [x-(b['h'] if b['sum'] else 0) for x in b['l']]; b['by'] = {}
            for i, (p, _) in enumerate(b['F']): b['by'].setdefault(p, []).append(i)
        for b in self.blocks:              # factor (n - z0) of the whole block, taken out of the matrix
            b['z'] = False
        self.maxlen = {f: max(map(len, words[f])) for f in words}; self.memo = {}
        for b in self.blocks:
            if b['sum']: self.maxlen['S0'] = max([self.maxlen['S0']]+[len(p) for p, _ in b['F']])
    def kernel(self, f, u, v):
        """K_f(u,v) as {(block, i, j): polynomial}, i, j ordered as given by u, v"""
        h = MARK[f]; J = canon(u+v, h); u, v = J[:len(u)], J[len(u):]; key = (f, u, v)
        if key in self.memo: return self.memo[key]
        pu, pv = canon(u, h), canon(v, h); d = {}
        if pu in self.words[f] and pv in self.words[f] or f == 'S0' and False:
            for k, b in enumerate(self.blocks):
                if b['f'] != f or b['sum']: continue
                for i in b['by'].get(pu, ()):
                    for j in b['by'].get(pv, ()):
                        g = egram(b['F'][i], b['F'][j], u, v, h)
                        if any(g): a = (k, min(i, j), max(i, j)); d[a] = padd(d.get(a, ()), g)
        if f == 'S0':
            for k, b in enumerate(self.blocks):
                if not b['sum']: continue
                for t in itertools.permutations(sorted(set(u)), b['h']):
                    m = {x: i for i, x in enumerate(t)}; W = canon(tuple(m.get(x, 100+x) for x in u+v), 0) if not t else None
                    dd = dict((i, i) for i in range(b['h'])); W = tuple(m[x] if x in m else dd.setdefault(100+x, len(dd)) for x in u+v); U, V = W[:len(u)], W[len(u):]
                    dv = dict((i, i) for i in range(b['h'])); pv = tuple(dv.setdefault(x, len(dv)) for x in V)
                    for i in b['by'].get(U, ()):
                        for j in b['by'].get(pv, ()):
                            g = egram(b['F'][i], b['F'][j], U, V, b['h'])
                            if any(g): a = (k, min(i, j), max(i, j)); d[a] = padd(d.get(a, ()), g)
        self.memo[key] = d; return d
    def factor(self, keys, n0):
        for b in self.blocks:
            if (b['f'], b['mu'], b['h']) in keys: b['z'] = True; b['e'] -= 1
        self.n0 = n0
    def coef(self, w, cn, scP=1):
        """coefficient of the word w in the right-hand side, with X_P = cn(n) - scP*P;  {(block,i<=j): poly}"""
        out = {}
        def acc(f, u, v, m):
            for a, g in self.kernel(f, u, v).items(): out[a] = padd(out.get(a, ()), pmul(g, m))
        for i in range(len(w)+1):
            u, r = w[:i][::-1], w[i:]
            if i <= self.maxlen['S0'] and len(r) <= self.maxlen['S0']: acc('S0', u, r, (1,))
            if r and i <= self.maxlen['Ak'] and len(r)-1 <= self.maxlen['Ak']:
                x = r[0]; sw = lambda t: tuple(0 if y == x else y+1 for y in t); acc('Ak', sw(u), sw(r[1:]), (1,))
            if i <= self.maxlen['T']:
                if len(r) <= self.maxlen['T']: acc('T', u, r, (0, 0, 1))
                if len(r) >= 4 and r[0] == r[3] and r[1] == r[2] and len(r)-4 <= self.maxlen['T']: acc('T', u, r[4:], (-1,))
            if 'P' in self.maxlen and i <= self.maxlen['P']:
                if len(r) <= self.maxlen['P']: acc('P', u, r, cn)
                if len(r) >= 2 and r[0] == r[1] and len(r)-2 <= self.maxlen['P']: acc('P', u, r[2:], (-scP,))
        for a in out:
            if self.blocks[a[0]]['z']: out[a] = pmul(out[a], (-self.n0, 1))
        return out
def wordlist(L):
    """patterns of length <= L up to reversal"""
    out = []
    for l in range(L+1):
        for w in rgs(l):
            if w <= canon(w[::-1], 0): out.append(w)
    return out
def target(w): return (0, -1, 1) if w == () else (-1,) if w == (0, 1, 1, 0) else ()
if __name__ == '__main__':
    # self-test of the features: different shapes are orthogonal, and the parameters span all invariant symmetric kernels
    import random
    for c in (2, 3, 4):
        p = tuple(range(c)); FF = {mu: feats([p], c, mu, 0) for mu in SHAPES[c]}; J = [canon(p+w, 0)[c:] for w in itertools.permutations(range(c))]
        for a in FF:
            for b in FF:
                z = all(not any(egram(f, g, p, v, 0)) for f in FF[a] for g in FF[b] for v in J); assert z == (a != b), (a, b, z)
        vec = [[pev(egram(f, g, p, v, 0), 2*c+3) for v in J] for a in FF for f in FF[a] for g in FF[a]]; print('c', c, 'dims', [len(FF[a]) for a in FF], 'rank', rank(vec), 'of', len(J)); assert rank(vec) == len(J)
