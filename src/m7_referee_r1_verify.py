"""Hostile referee round 1 for m = 7 and for the 2/pi^2 lower-bound theorem.
Standalone: standard library, numpy, sympy only. No project module is imported.
usage: python m7_referee_r1_verify.py [details.json]      exit code 0 iff every check passes.
The parts are independent and run as parallel subprocesses (--part NAME runs one of them)."""
import os
os.environ['OPENBLAS_NUM_THREADS'] = '2'
import sys, json, math, time, itertools, subprocess
from fractions import Fraction as Fr
from math import comb, gcd, factorial
import numpy as np
import sympy as sp

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'workspace')
T0 = time.time(); RES = []; INFO = {}


def check(name, ok, detail=''):
    RES.append(dict(name=name, ok=bool(ok), detail=str(detail)))
    print('[%s] %6.1fs %s %s' % ('PASS' if ok else 'FAIL', time.time()-T0, name, detail), flush=True)
    return bool(ok)


def load(f):
    with open(os.path.join(ROOT, f)) as h: return json.load(h)


def falling(a, k):
    r = 1
    for i in range(k): r *= a-i
    return r


# ---------------------------------------------------------------- polynomials (lists, low degree first)
def padd(a, b):
    if len(a) < len(b): a, b = b, a
    return [x+(b[i] if i < len(b) else 0) for i, x in enumerate(a)]


def pmul(a, b):
    if not a or not b: return []
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i+j] += x*y
    return r


def ptrim(a):
    a = list(a)
    while a and a[-1] == 0: a.pop()
    return a


def pev(a, x):
    r = Fr(0)
    for c in reversed(a): r = r*x+c
    return r


# ---------------------------------------------------------------- kernels
def firstocc(seq):
    d = {}
    return tuple(d.setdefault(c, i) for i, c in enumerate(seq))


def kkey(u, v):
    """orbit of (u,v) under renaming of the unmarked letters; 'k' is the marked letter"""
    return (len(u),)+firstocc(('k',)+tuple(u)+tuple(v))


class Cert:
    def __init__(self, side):
        c = load('m7_uniform_cert_%s.json' % side); self.side = side; self.n0 = c['n0']; self.e = c['e']
        assert c['m'] == 7 and c['side'] == side
        self.sign = 1 if side == 'L' else -1
        self.K = {0: {}, 1: {}}; self.clash = 0; self.raw = len(c['kernel'])
        for t in c['kernel']:
            num = ptrim([Fr(a) for a in t['num']]); X = 0 if t['X'] == 'A0' else 1
            for a, b in ((t['u'], t['v']), (t['v'], t['u'])):
                k = kkey(a, b)
                if k in self.K[X] and self.K[X][k] != num: self.clash += 1
                self.K[X][k] = num
        self.den = [Fr(1)]
        for j, m in enumerate(self.e):
            for _ in range(m): self.den = pmul(self.den, [Fr(1), Fr(-j)])


def rgs(L):
    def rec(p, m):
        if len(p) == L: yield tuple(p); return
        for c in range(m+1): yield from rec(p+[c], max(m, c+1))
    yield from rec([], 0)


def residuals(C, K0, K1):
    """number of word patterns, number of non-zero residual polynomials (common denominator removed)"""
    tot = bad = 0
    for L in range(8):
        for w in rgs(L):
            tot += 1; r = []
            for i in range(L+1):                       # u* v,  u = reversed prefix
                if i <= 3 and L-i <= 3: r = padd(r, K0[kkey(w[:i][::-1], w[i:])])
            for i in range(L):                         # u* A_c v with c = w[i]; -K0 from A_0 = I - sum A
                if i <= 3 and L-1-i <= 3:
                    u, v = w[:i][::-1], w[i+1:]
                    r = padd(r, [-a for a in K0[kkey(u, v)]])
                    m = lambda z: tuple('k' if a == w[i] else a for a in z)
                    r = padd(r, K1[kkey(m(u), m(v))])
            tgt = list(C.den) if L == 0 else []
            # n^7/(n)_7 = 1/prod_{j<=6}(1-jx), and den = prod_{j=1..6}(1-jx)
            if L == 7 and len(set(w)) == 7: tgt = padd(tgt, [Fr(C.sign)])
            if ptrim(padd(r, [-a for a in tgt])): bad += 1
    return tot, bad


# ---------------------------------------------------------------- full kernels at a fixed n
def words(n): return [w for L in range(4) for w in itertools.product(range(n), repeat=L)]


def pair_codes(n, prefix):
    """for all word pairs: code of (|u|, first-occurrence sequence of prefix+u+v)"""
    W = words(n); off = [0, 1, 1+n, 1+n+n*n, len(W)]
    out = np.zeros((len(W), len(W)), dtype=np.int64); pl = len(prefix)
    for a in range(4):
        for b in range(4):
            U = np.array(W[off[a]:off[a+1]], dtype=np.int64).reshape(n**a, a)
            V = np.array(W[off[b]:off[b+1]], dtype=np.int64).reshape(n**b, b)
            cols = [np.full((n**a, n**b), c, dtype=np.int64) for c in prefix]
            cols += [np.broadcast_to(U[:, i][:, None], (n**a, n**b)) for i in range(a)]
            cols += [np.broadcast_to(V[:, i][None, :], (n**a, n**b)) for i in range(b)]
            code = np.full((n**a, n**b), a, dtype=np.int64)
            for i, c in enumerate(cols):
                f = np.full(c.shape, i, dtype=np.int64)
                for j in range(i-1, -1, -1): f = np.where(cols[j] == c, j, f)
                code = code*11+f
            out[off[a]:off[a+1], off[b]:off[b+1]] = code*4+b
    return W, out


def code_of(key, lb):
    r = key[0]
    for f in key[1:]: r = r*11+f
    return r*4+lb


def kernel_full(C, X, n):
    """returns words, index matrix, list of exact values. X=1: marked letter is 0. X=0: marked letter -1 (absent)."""
    W, code = pair_codes(n, (0 if X else -1,))
    uq, inv = np.unique(code, return_inverse=True); inv = inv.reshape(code.shape)
    look = {}
    for k in C.K[X]:
        lb = len(k)-2-k[0]; look[code_of(k, lb)] = k
    x = Fr(1, n); d = pev(C.den, x)
    vals = [pev(C.K[X][look[int(c)]], x)/d for c in uq]
    return W, inv, vals


def rank_mod(M, p):
    M = M.copy() % p; N = len(M); r = 0
    for c in range(N):
        piv = np.nonzero(M[r:, c])[0]
        if len(piv) == 0: continue
        i = r+piv[0]
        if i != r: M[[r, i]] = M[[i, r]]
        M[r, c:] = M[r, c:]*pow(int(M[r, c]), -1, p) % p
        f = M[r+1:, c].copy(); nz = np.nonzero(f)[0]
        if len(nz): M[r+1+nz, c:] = (M[r+1+nz, c:]-f[nz][:, None]*M[r, c:][None, :]) % p
        r += 1
    return r


# ---------------------------------------------------------------- exact definiteness
def to_int(M):
    L = 1
    for r in M:
        for a in r: d = Fr(a).denominator; L = L*d//gcd(L, d)
    A = np.array([[int(a*L) for a in r] for r in M], dtype=object); g = 0
    for a in A.flat: g = gcd(g, a)
    return A//g if g else A


def pivots_pos(M):
    """exact fraction-free LDL^T; True iff positive definite (all leading minors > 0)"""
    A = to_int(M); k = len(A); prev = 1
    for i in range(k):
        p = A[i, i]
        if p <= 0: return False
        if i+1 < k:
            c = A[i+1:, i].copy(); A[i+1:, i+1:] = (A[i+1:, i+1:]*p-np.outer(c, c))//prev
        prev = p
    return True


def psd_ldl(M, sgn=lambda a: (a > 0)-(a < 0)):
    """exact LDL^T allowing zero pivots; returns (is_psd, rank)"""
    A = [list(r) for r in M]; k = len(A); rank = 0
    for i in range(k):
        s = sgn(A[i][i])
        if s < 0: return False, rank
        if s == 0:
            if any(sgn(A[i][j]) != 0 for j in range(i+1, k)): return False, rank
            continue
        rank += 1
        for a in range(i+1, k):
            if sgn(A[a][i]) == 0: continue
            f = A[a][i]/A[i][i]
            for b in range(i+1, k): A[a][b] = A[a][b]-f*A[i][b]
    return True, rank


# ---------------------------------------------------------------- isotypic blocks, rebuilt from polytabloids
SHAPES = {'0': (), '1': (1,), '2': (2,), '11': (1, 1), '3': (3,), '21': (2, 1), '111': (1, 1, 1)}


def perm_sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i): s = -s if p[j] > p[i] else s
    return s


def boxes(mu): return [(r, c) for r, l in enumerate(mu) for c in range(l)]


def syts(mu):
    B = boxes(mu); out = []
    for p in itertools.permutations(range(len(B))):
        f = dict(zip(B, p))
        if all((r, c+1) not in f or f[(r, c)] < f[(r, c+1)] for r, c in B) and all((r+1, c) not in f or f[(r, c)] < f[(r+1, c)] for r, c in B): out.append(p)
    return out


def basis(mu, X):
    """(word pattern, filling of the lower boxes by letter slots). slots 0..t-1; 'k' marked letter"""
    out = []; j = sum(mu)
    for L in range(4):
        pats = set()
        for w in itertools.product((['k'] if X else [])+list(range(3)), repeat=L):
            seen = [];  [seen.append(c) for c in w if c != 'k' and c not in seen]
            if seen == list(range(len(seen))): pats.add((w, len(seen)))
        for w, t in sorted(pats, key=str):
            for S in itertools.combinations(range(t), j):
                for f in syts(mu): out.append((w, t, tuple(S[i] for i in f)))
    return out


def col_group(mu):
    """signed permutations of the named elements ('T',c), ('L',r,c) preserving columns"""
    ncol = mu[0] if mu else 0; cols = []
    for c in range(ncol): cols.append([('T', c)]+[('L', r, c) for r in range(len(mu)) if mu[r] > c])
    out = []
    for ps in itertools.product(*[list(itertools.permutations(range(len(c)))) for c in cols]):
        m = {}; s = 1
        for c, p in zip(cols, ps):
            s *= perm_sign(p)
            for i, q in enumerate(p): m[c[i]] = c[q]
        out.append((s, m))
    return out


def row_group(mu):
    out = []
    for ps in itertools.product(*[list(itertools.permutations(range(l))) for l in mu]):
        out.append({('L', r, c): ('L', r, p[c]) for r, p in enumerate(ps) for c in range(mu[r])})
    return out


def placements(free, tops, ng):
    """assign distinct first-row elements (tops, old generics, new generics in order) to the free slots"""
    def rec(i, used, g):
        if i == free: yield tuple(used), g; return
        for e in tops+[('g', a) for a in range(g)]:
            if e not in used: yield from rec(i+1, used+[e], g)
        yield from rec(i+1, used+[('g', g)], g+1)
    yield from rec(0, [], ng)


def poly_falling(shift, g):
    r = [Fr(1)]
    for i in range(g): r = pmul(r, [Fr(-shift-i), Fr(1)])       # (n-shift)(n-shift-1)...
    return r


_blk = {}


def block_structure(mu, X):
    """entries as {pattern key: polynomial in n}, scaled later by x^(f_a+f_b)"""
    if (mu, X) in _blk: return _blk[(mu, X)]
    B = basis(mu, X); j = sum(mu); tops = [('T', c) for c in range(mu[0] if mu else 0)]
    bx = [('L', r, c) for r, c in boxes(mu)]; RG = row_group(mu); CG = col_group(mu); k = len(B); S = {}
    for a in range(k):
        wa, ta, fa = B[a]; fra = [s for s in range(ta) if s not in fa]
        for b in range(a, k):
            wb, tb, fb = B[b]; frb = [s for s in range(tb) if s not in fb]; ent = {}
            for ra in RG:
                base = {s: ra[bx[i]] for i, s in enumerate(fa)}
                for pa, g in placements(len(fra), tops, 0):
                    ma = dict(base); ma.update(zip(fra, pa)); ma['k'] = 'k'; ua = tuple(ma[c] for c in wa)
                    for rb in RG:
                        bb = {s: rb[bx[i]] for i, s in enumerate(fb)}
                        for pb, g2 in placements(len(frb), tops, g):
                            mb = dict(bb); mb.update(zip(frb, pb)); mb['k'] = 'k'
                            for sg, cm in CG:
                                ub = tuple(cm.get(mb[c], mb[c]) for c in wb)
                                key = (kkey(ua, ub), g2, ua == ub); ent[key] = ent.get(key, 0)+sg
            S[(a, b)] = {q: c for q, c in ent.items() if c}
    shift = (1 if X else 0)+j+len(tops)                       # first-row elements that are not tops
    _blk[(mu, X)] = (B, S, shift); return _blk[(mu, X)]


def block_matrix(C, mu, X):
    """polynomial matrix in x = 1/n : D B D * den(x), D = diag(n^-f)"""
    B, S, shift = block_structure(mu, X); k = len(B); M = [[None]*k for _ in range(k)]; j = sum(mu)
    f = [t-j for _, t, _ in B]
    for (a, b), ent in S.items():
        e = f[a]+f[b]; r = []
        by = {}
        for (key, g, _), c in ent.items(): by.setdefault(g, []).append((key, c))
        for g, lst in by.items():
            q = []
            for key, c in lst: q = padd(q, [c*z for z in C.K[X][key]])
            cnt = poly_falling(shift, g); assert len(cnt)-1 <= e
            r = padd(r, pmul(([Fr(0)]*(e-len(cnt)+1))+cnt[::-1], q))
        M[a][b] = M[b][a] = ptrim(r)
    return B, f, M


def gram_ok(mu, X, N0):
    """basis vectors independent for every n >= N0: per word pattern, leading minors of the Gram matrix are
    polynomials in s = n - N0 with nonnegative coefficients and positive constant term"""
    B, S, shift = block_structure(mu, X); s = sp.symbols('s'); groups = {}
    for i, b in enumerate(B): groups.setdefault(b[0], []).append(i)
    for idx in groups.values():
        G = sp.zeros(len(idx))
        for p, a in enumerate(idx):
            for q, b in enumerate(idx):
                e = S[(min(a, b), max(a, b))]; v = 0
                for (key, g, same), c in e.items():
                    if same: v += c*sp.Mul(*[(s+N0-shift-i) for i in range(g)])
                G[p, q] = sp.expand(v)
        for r in range(1, len(idx)+1):
            d = sp.Poly(sp.expand(G[:r, :r].det(method='berkowitz')), s).all_coeffs()
            if d[-1] <= 0 or any(c < 0 for c in d): return False
    return True


def bernstein(M, lo, hi, D):
    """Bernstein coefficient matrices on [lo,hi] at degree D (= positive multiples of the coefficients after the Moebius map)"""
    k = len(M); out = [[[None]*k for _ in range(k)] for _ in range(D+1)]; h = hi-lo
    for a in range(k):
        for b in range(a, k):
            q = []
            for c in reversed(M[a][b]): q = padd(pmul(q, [lo, h]), [c])
            q = q+[Fr(0)]*(D+1-len(q))
            for i in range(D+1):
                out[i][a][b] = out[i][b][a] = sum((q[l]*Fr(comb(i, l), comb(D, l)) for l in range(i+1)), Fr(0))
    return out


def deg(M): return max(len(p) for r in M for p in r)-1


def positive_on(M, lo, hi, depth=8):
    """adaptive exact proof of positive definiteness on [lo,hi]; returns list of intervals or None"""
    if all(pivots_pos(B) for B in bernstein(M, lo, hi, deg(M))): return [(lo, hi)]
    if depth == 0: return None
    mid = (lo+hi)/2; a = positive_on(M, lo, mid, depth-1)
    if a is None: return None
    b = positive_on(M, mid, hi, depth-1)
    return None if b is None else a+b


def cancel(M):
    """divide by all common factors (1 - jx) and by common powers of x"""
    M = [[list(p) for p in r] for r in M]; fac = []
    for j in range(1, 7):
        while True:
            ok = True; N = []
            for r in M:
                R = []
                for p in r:
                    q = []; c = Fr(0)
                    for a in p: c = a+j*c; q.append(c)
                    if p and q[-1] != 0: ok = False; break
                    R.append(ptrim(q[:-1]))
                if not ok: break
                N.append(R)
            if not ok: break
            M = N; fac.append(j)
    return M, fac


def eval_block(M, x): return [[pev(p, x) for p in r] for r in M]


# ---------------------------------------------------------------- concrete matrices
def dp_sum(A, m):
    """sum over injective m-tuples of A[i1]...A[im], recursion over index subsets"""
    n, d = A.shape[0], A.shape[1]; cur = {0: np.eye(d, dtype=A.dtype)}
    for _ in range(m):
        nx = {}
        for S, P in cur.items():
            for i in range(n):
                if not S >> i & 1:
                    T = S | 1 << i; Q = P@A[i]; nx[T] = nx[T]+Q if T in nx else Q
        cur = nx
    return sum(cur.values())


def spot(C, n, d, slack, rng, KF):
    G = rng.normal(size=(n, d, d))+1j*rng.normal(size=(n, d, d)); A = np.einsum('kai,kbi->kab', G, G.conj())
    S = A.sum(0); w, V = np.linalg.eigh(S)
    if slack: A = A*0.8/w[-1]
    else:
        R = V@np.diag(w**-0.5)@V.conj().T; A = np.array([R@a@R for a in A])
    A = (A+A.conj().transpose(0, 2, 1))/2; A0 = np.eye(d)-A.sum(0)
    W = dp_sum(A, 7)*(n**7/falling(n, 7)); ws = words(n); P = np.zeros((len(ws), d, d), complex); pos = {q: i for i, q in enumerate(ws)}
    for i, q in enumerate(ws): P[i] = np.eye(d) if not q else P[pos[q[:-1]]]@A[q[-1]]
    def term(K, X, PP):
        Q = (K@PP.reshape(len(ws), -1)).reshape(PP.shape)
        return np.einsum('uba,bc,ucd->ad', PP.conj(), X, Q)
    R0 = term(KF[0], A0, P); R1 = np.zeros((d, d), complex)
    for k in range(n):
        sw = np.array([pos[tuple(k if c == 0 else 0 if c == k else c for c in q)] for q in ws]); R1 += term(KF[1], A[k], P[sw])
    return np.abs(np.eye(d)+C.sign*W-R0-R1).max(), min(np.linalg.eigvalsh((R0+R0.conj().T)/2)[0], np.linalg.eigvalsh((R1+R1.conj().T)/2)[0])


# ---------------------------------------------------------------- exact sums over tuples, CRT, entries a + b sqrt(q)
def primes_below(top, k):
    out = []; p = top
    while len(out) < k:
        p -= 1
        if p % 2 and all(p % a for a in range(3, int(p**0.5)+1, 2)): out.append(p)
    return out


PR = primes_below(2**29, 14)


def crt_signed(res):
    M = 1; x = 0
    for r, p in res:
        x += M*((r-x)*pow(M, -1, p) % p); M *= p
    return (x-M if x > M//2 else x), M


def quad_form_tuples(A, B, q, m, v, mode, bound):
    """v^T (sum over injective m-tuples of prod (A_i + B_i sqrt q)) v, integer arrays, exact via CRT.
    returns (a, b) for a + b sqrt q.  mode 'tuple': every tuple has its own vector.  mode 'subset': recursion over index sets."""
    n, d = len(A), len(v); ra = []; rb = []; M = 1
    for p in PR:
        Ap = np.array(A % p, dtype=np.int64); Bp = np.array(B % p, dtype=np.int64) if B is not None else None; qp = q % p
        vp = np.array([a % p for a in v], dtype=np.int64)
        X = vp[None, :].copy(); Y = np.zeros_like(X); S = np.zeros(1, dtype=np.int64)
        for _ in range(m):
            Xs, Ys, Ss = [], [], []
            for i in range(n):
                sel = (S >> i & 1) == 0
                if not sel.any(): continue
                x, y = X[sel], Y[sel]; At = Ap[i].T
                if Bp is None: xx = x@At % p; yy = np.zeros_like(xx)
                else:
                    Bt = Bp[i].T; xx = (x@At % p+(y@Bt % p)*qp) % p; yy = (y@At % p+x@Bt % p) % p
                Xs.append(xx); Ys.append(yy); Ss.append(S[sel] | 1 << i)
            X, Y, S = np.concatenate(Xs), np.concatenate(Ys), np.concatenate(Ss)
            if mode == 'subset':
                o = np.argsort(S, kind='stable'); S = S[o]; st = np.concatenate([[0], np.nonzero(np.diff(S))[0]+1])
                X = np.add.reduceat(X[o], st, axis=0) % p; Y = np.add.reduceat(Y[o], st, axis=0) % p; S = S[st]
        ntup = len(S)
        ra.append((int((X.sum(0) % p*vp % p).sum() % p), p)); rb.append((int((Y.sum(0) % p*vp % p).sum() % p), p)); M *= p
        if M > 4*bound: break
    else: raise RuntimeError('not enough primes')
    return crt_signed(ra)[0], crt_signed(rb)[0], ntup


def exact_rayleigh(As, m, v, Bs=None, q=Fr(0), mode='tuple'):
    """<v, W_{m,n} v>/<v,v> with W the average over injective m-tuples; A_i = As[i] + Bs[i] sqrt(q); returns rational and sqrt parts"""
    n = len(As); qi = Fr(q).numerator*Fr(q).denominator; qd = Fr(q).denominator      # sqrt q = sqrt(qi)/qd
    L = 1
    for M in [As]+([Bs] if Bs is not None else []):
        for a in M:
            for r in a:
                for z in r: dd = Fr(z).denominator*qd; L = L*dd//gcd(L, dd)
    A = np.array([[[int(Fr(z)*L) for z in r] for r in a] for a in As], dtype=object)
    B = np.array([[[int(Fr(z)*L/qd) for z in r] for r in a] for a in Bs], dtype=object) if Bs is not None else None
    s = math.isqrt(abs(qi))+1
    row = max(max(sum(abs(z) for z in A[i][r])+(s*sum(abs(z) for z in B[i][r]) if B is not None else 0) for r in range(len(v))) for i in range(n))
    bound = falling(n, m)*row**m*max(abs(a) for a in v)*sum(abs(a) for a in v)
    a, b, cnt = quad_form_tuples(A, B, qi, m, v, mode, bound)
    assert mode != 'tuple' or cnt == falling(n, m)
    c = Fr(1, falling(n, m)*L**m*sum(z*z for z in v)); return a*c, b*c      # b multiplies sqrt(qi)


def family(n, be, k2):
    """A_j = R_j + kappa S_j"""
    R = []; S = []; be = Fr(be)
    for j in range(n):
        z = [Fr(int(i == j))-Fr(1, n) for i in range(n)]
        R.append([[(1-be)*int(a == b)+be/n+be*n*z[a]*z[b] for b in range(n)] for a in range(n)])
        S.append([[z[a]+z[b] for b in range(n)] for a in range(n)])
    return R, S


class Q2:
    """a + b sqrt(q), exact ordered field arithmetic (q > 0 not a square, or b = 0)"""
    q = Fr(1)
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0): s.a = Fr(a); s.b = Fr(b)
    def __sub__(s, o): return Q2(s.a-o.a, s.b-o.b)
    def __mul__(s, o): return Q2(s.a*o.a+s.b*o.b*Q2.q, s.a*o.b+s.b*o.a)
    def __truediv__(s, o):
        d = o.a*o.a-o.b*o.b*Q2.q; return s*Q2(o.a/d, -o.b/d)
    def sgn(s):
        f = lambda t: (t > 0)-(t < 0); a, b = f(s.a), f(s.b)
        if a == 0 or b == 0 or a == b: return a or b
        return a*f(s.a*s.a-s.b*s.b*Q2.q)


def c_rec(m, be, k2):
    c = [Fr(1), Fr(1)]
    for _ in range(m-1): c.append((2-2*be)*c[-1]-(1-2*be+k2)*c[-2])
    return c[m]


def c_mat(m, be, k2):
    """(M^m)_00 with sqrt(k2) removed by a diagonal similarity: M ~ [[1,-k2],[1,1-2b]]"""
    x, y = Fr(1), Fr(0)
    for _ in range(m): x, y = x-k2*y, x+(1-2*be)*y
    return x


def equivariant_rayleigh(n, m, be, k2):
    """explicit n x n matrices; F(S) = sum over orderings of S of the product applied to 1; F(sigma S) = sigma F(S),
    so F({0..k-1}) = sum_i A_i * (F({0..k-2}) with the letters moved). Pair arithmetic in kappa."""
    R, S = family(n, be, k2)
    for A in (R, S):                                         # equivariance under the transpositions (0 t) and (t t+1)
        for t in range(n-1):
            p = list(range(n)); p[t], p[t+1] = p[t+1], p[t]
            assert all(A[p[j]][p[a]][p[b]] == A[j][a][b] for j in (t, t+1, 0) for a in range(n) for b in range(n))
    X = [Fr(1)]*n; Y = [Fr(0)]*n
    for k in range(1, m+1):
        nX = [Fr(0)]*n; nY = [Fr(0)]*n
        for i in range(k):                                    # last factor i, previous set {0..k-1}\{i}: swap i <-> k-1
            p = list(range(n)); p[i], p[k-1] = p[k-1], p[i]
            x = [X[p[a]] for a in range(n)]; y = [Y[p[a]] for a in range(n)]
            for a in range(n):
                nX[a] += sum(R[i][a][b]*x[b]+k2*S[i][a][b]*y[b] for b in range(n))
                nY[a] += sum(R[i][a][b]*y[b]+S[i][a][b]*x[b] for b in range(n))
        X, Y = nX, nY
    # sum over all sets of size m of 1.F(S) = C(n,m) * 1.F(S0)
    c = Fr(comb(n, m), falling(n, m)*n); return sum(X)*c, sum(Y)*c


def half_turns(m, n):
    """floor(m s/pi), s = arg((n-1) + i sqrt(2n-1)) in (0,pi/2): exact count of sign changes of Im z^k; also reports exact hits"""
    a, b, q = n-1, 1, 2*n-1; x, y = 1, 0; cnt = 0; sg = 1
    for _ in range(m):
        x, y = x*a-y*b*q, x*b+y*a
        if y*sg < 0: cnt += 1; sg = -sg
        elif y == 0: return cnt+1, True
    return cnt, False


# ================================================================ Audit 1
def a1_identity(side):
    if True:
        C = Cert(side)
        check('A1 %s format: 1008 entries, symmetric data consistent, den = prod_(j=1..6)(1-jx)' % side,
              C.raw == 1008 and C.clash == 0 and C.e == [0, 1, 1, 1, 1, 1, 1] and C.n0 == {'L': 11, 'U': 9}[side])
        t, b = residuals(C, C.K[0], C.K[1])
        check('A1.1 %s identity on all word patterns, rational functions of n' % side, t == 1156 and b == 0, '%d patterns, %d nonzero' % (t, b))
        C.sign = -C.sign; _, b1 = residuals(C, C.K[0], C.K[1]); C.sign = -C.sign
        k = kkey((0, 1), (2,)); K2 = dict(C.K[0]); K2[k] = padd(K2[k], [Fr(1, 2**14)]); _, b2 = residuals(C, K2, C.K[1])
        check('A1.1 %s control: wrong sign and changed entry are detected' % side, b1 > 0 and b2 > 0, (b1, b2))


def a1_full(side):
    rng = np.random.default_rng(20261222); P = PR[0]; C = Cert(side)
    for ns in ((9, 10) if side == 'U' else (11, 12),):
        worst = 0; low = 1
        for n in ns:
            KF = []
            for X in (0, 1):
                W, inv, vals = kernel_full(C, X, n); F = np.array([float(v) for v in vals])[inv]; KF.append(F)
                if n == ns[0]:
                    N = len(W); nullity = 1 if (side, X) == ('U', 1) else 0; ev = np.linalg.eigvalsh(F)
                    Mp = np.array([v.numerator*pow(v.denominator, -1, P) % P for v in vals], dtype=np.int64)[inv]
                    rk = rank_mod(Mp, P); ker = True
                    if nullity:                               # exact kernel vector n^-|w| via counts of values per row
                        L = np.array([len(w) for w in W]); reps = {}
                        for r, w in enumerate(W): reps.setdefault(firstocc((0,)+w), r)          # one row per orbit suffices
                        ker = all(sum(int(c)*vals[t]*Fr(1, n**l) for l in range(4) for t, c in enumerate(np.bincount(inv[r][L == l], minlength=len(vals))) if c) == 0 for r in reps.values())
                    sym = np.array_equal(inv, inv.T) or all(vals[a] == vals[b] for a, b in set(zip(inv.ravel().tolist(), inv.T.ravel().tolist())))
                    check('A1.4 %s:K_%d full kernel n=%d size %d: symmetric, nullity %d (rank mod p %s), PSD' % (side, X, n, N, nullity, 'and exact kernel vector' if nullity else 'full'),
                          sym and rk == N-nullity and ker and ev[nullity] > 1e-6 and ev[0] > -1e-9*ev[-1], 'eig %.3g, %.3g .. %.3g' % (ev[0], ev[1], ev[-1]))
                    INFO['full_%s_K%d_n%d' % (side, X, n)] = dict(size=N, rank=rk, eig_low=[float(e) for e in ev[:3]], eig_max=float(ev[-1]))
            for d in (2, 3):
                for slack in (False, True):
                    e, l = spot(C, n, d, slack, rng, KF); worst = max(worst, e); low = min(low, l)
        check('A1.2 %s random complex PSD tuples n=%s d=2,3, A_0 = 0 and A_0 > 0' % (side, ns), worst < 1e-12 and low > -1e-12, 'max error %.2e, smallest eigenvalue of a summand %.3g' % (worst, low))


def a1_basis():
    for X in (0, 1):
        for N in range(8, 14):
            dims = {'0': 1, '1': N-1, '2': N*(N-3)//2, '11': (N-1)*(N-2)//2, '3': N*(N-1)*(N-5)//6, '21': N*(N-2)*(N-4)//3, '111': (N-1)*(N-2)*(N-3)//6}
            tot = sum(dims[s]*len(basis(mu, X)) for s, mu in SHAPES.items()); L = N+X
            if tot != 1+L+L*L+L**3: check('A1.3 completeness', False, (X, N)); break
        else: continue
    check('A1.3 completeness: sum(multiplicity*dim) = number of words (degree 3 in N, 6 values)', True, {X: [len(basis(mu, X)) for mu in SHAPES.values()] for X in (0, 1)})
    check('A1.3 block basis independent for every n >= 8 (Gram minors)', all(gram_ok(mu, X, 8+X) for X in (0, 1) for mu in SHAPES.values()))


def a1_blocks(side):
    if True:
        C = Cert(side); n0 = C.n0; summ = {}; good = True; neg = []
        for X in (0, 1):
            for s, mu in SHAPES.items():
                B, f, M = block_matrix(C, mu, X); name = ('A0_' if X == 0 else 'Ak_')+s
                below = eval_block(M, Fr(1, n0-1))
                if (side, name) == ('U', 'Ak_0'):
                    kv = [[Fr(0)]*(len(b[0])-f[i])+[Fr(1)] for i, b in enumerate(B)]
                    z = all(not ptrim([sum(t) for t in itertools.zip_longest(*[pmul(M[a][b], kv[b]) for b in range(len(B))], fillvalue=Fr(0))]) for a in range(len(B)))
                    good &= check('A1.3 U:Ak_0 kernel vector n^-|w| exact as polynomial identity; empty word has entry 1', z and B[0][0] == () and kv[0] == [Fr(1)])
                    M = [r[1:] for r in M[1:]]; below = [r[1:] for r in below[1:]]
                if not pivots_pos(below) and not psd_ldl(below)[0]: neg.append(name)
                iv = positive_on(M, Fr(0), Fr(1, n0)); ok = iv is not None
                if ok: ok = iv[0][0] == 0 and iv[-1][1] == Fr(1, n0) and all(a[1] == b[0] for a, b in zip(iv, iv[1:]))
                good &= ok; Mc, fac = cancel(M); D = deg(Mc); mult = None; tail = None
                for p in range(0, 9):
                    if all(pivots_pos(Q) for Q in bernstein(Mc, Fr(0), Fr(1, n0), D+p)): mult = p; break
                if mult is None:
                    for t in range(n0+1, 61):
                        for p in range(0, 7):
                            if all(pivots_pos(Q) for Q in bernstein(Mc, Fr(0), Fr(1, t), D+p)): tail = (t, p); break
                        if tail: break
                    if tail: good &= check('%s:%s finite points n=%d..%d positive definite exactly' % (side, name, n0, tail[0]-1), all(pivots_pos(eval_block(Mc, Fr(1, n))) for n in range(n0, tail[0])))
                summ[name] = dict(size=len(M), degree=deg(M), intervals=[[str(a), str(b)] for a, b in iv] if iv else None, cancelled_factors=fac, degree_after_cancelling=D, n_power_multiplier=mult, tail=tail)
                print('   ', side, name, {k: (len(v) if k == 'intervals' and v else v) for k, v in summ[name].items()}, flush=True)
        INFO['blocks_'+side] = summ
        check('A1.3 %s all 14 isotypic blocks positive on 0 <= 1/n <= 1/%d, exact LDL^T, no gaps' % (side, n0), good and len(summ) == 14)
        check('A1.4 %s control: kernel not PSD at n = %d (exact pivots)' % (side, n0-1), len(neg) > 0, neg)


def a1_frobenius(side, X):
    """second argument: restriction to vectors fixed by S_(N-3) (Frobenius reciprocity)"""
    C = Cert(side); n0 = C.n0
    if True:
        if True:
            n = n0; W, inv, vals = kernel_full(C, X, n); pre = tuple(range(3+X))
            orb = [firstocc(pre+w)+(len(w),) for w in W]; ids = {o: i for i, o in enumerate(dict.fromkeys(orb))}; oi = np.array([ids[o] for o in orb]); r = len(ids); V = len(vals)
            cd = (oi[:, None]*r+oi[None, :])*V+inv; uq, ct = np.unique(cd, return_counts=True); R = [[Fr(0)]*r for _ in range(r)]
            for c, t in zip(uq.tolist(), ct.tolist()): R[c//V//r][c//V % r] += t*vals[c % V]
            if (side, X) == ('U', 1):
                y = [Fr(1, n**o[-1]) for o in ids]; z = all(sum(a*b for a, b in zip(row, y)) == 0 for row in R); R = [row[1:] for row in R[1:]]
            else: z = True
            check('A1.4 %s:K_%d at n=%d: exact PSD via S_(N-3)-fixed vectors, size %d' % (side, X, n, r), z and pivots_pos(R) and r == (173 if X else 99))


def a1_lean(side):
    C = Cert(side)
    if True:
        same = sum(1 for k, v in C.K[1].items() if k[0] == 3 and len(k) == 8 and v == C.K[0].get(kkey_unmark(k)))
        cub = sum(1 for k in C.K[1] if k[0] == 3 and len(k) == 8)
        lin = sum(1 for X in (0, 1) for k, v in C.K[X].items() if is_linear(v, C.den)); tot = len(C.K[0])+len(C.K[1])
        d3 = all(ptrim(padd(v, [-a for a in C.K[0][kkey_unmark(k)]])) == ([Fr(C.sign)] if len(set(k[1:])) == 7 else []) for k, v in C.K[1].items() if k[0] == 3 and len(k) == 8)
        check('LEAN %s cubic-cubic block: K_1 = K_0, plus sign*n^7/(n)_7 at the all-distinct pattern' % side, d3, '%d of %d equal; %d of %d ordered entries are a + b/n' % (same, cub, lin, tot))
        INFO['lean_'+side] = dict(cubic_equal=same, cubic_total=cub, linear_entries=lin, ordered_entries=tot)


def kkey_unmark(k):
    """key of the K_0 entry with the same two words, the marked letter read as an ordinary letter"""
    s = k[2:]; a = k[0]; return kkey(s[:a], s[a:])


def is_linear(v, den):
    """v/den = a + b x ?"""
    a = pev(v, Fr(0)); r = padd(v, [-a*c for c in den]); b = r[1] if len(r) > 1 else Fr(0)
    return not ptrim(padd(r, [-b*c for c in [Fr(0)]+den]))


# ================================================================ Audit 2
def desa(m, n): return sum(Fr((-1)**k*comb(m, 2*k), (n-1)**k) for k in range(m//2+1))


def fam_psd(n, be, k2):
    r = Fr(math.isqrt(k2.numerator), math.isqrt(k2.denominator))
    R, S = family(n, be, k2); tot = [[sum(R[j][a][b] for j in range(n)) for b in range(n)] for a in range(n)]; tos = [[sum(S[j][a][b] for j in range(n)) for b in range(n)] for a in range(n)]
    summ = all(tot[a][b] == n*int(a == b) and tos[a][b] == 0 for a in range(n) for b in range(n))
    if r*r == k2: return summ and all(psd_ldl([[R[j][a][b]+r*S[j][a][b] for b in range(n)] for a in range(n)])[0] for j in range(n))
    Q2.q = k2; return summ and all(psd_ldl([[Q2(R[j][a][b], S[j][a][b]) for b in range(n)] for a in range(n)], sgn=lambda t: t.sgn())[0] for j in range(n))


def audit2():
    for n, val in ((7, Fr(-337, 216)), (8, Fr(-64, 49)), (9, Fr(-559, 512))):
        k2 = Fr(1, n-1); R, S = family(n, 0, k2); a, b = exact_rayleigh(R, 7, [1]*n, S, k2, 'tuple')
        check('A2.1 (7,%d) De Sa: PSD, sum = nI, all %d tuples' % (n, falling(n, 7)), a == val == desa(7, n) and b == 0 and fam_psd(n, 0, k2), a)
    rat = {}
    for n, k in ((7, Fr(2, 5)), (8, Fr(3, 8)), (8, Fr(1, 2)), (9, Fr(1, 3)), (10, Fr(2, 5)), (10, Fr(9, 20)), (10, Fr(3, 7))):
        be = (k*k*(n-1)-1)/(n-2); R, S = family(n, be, k*k); A = [[[R[j][a][b]+k*S[j][a][b] for b in range(n)] for a in range(n)] for j in range(n)]
        v, _ = exact_rayleigh(A, 7, [1]*n, mode='subset'); ok = v == c_rec(7, be, k*k) and fam_psd(n, be, k*k)
        rat['n=%d kappa=%s beta=%s' % (n, k, be)] = str(v)
        if n < 10 or v < -1: check('A2.1 (7,%d) rational matrices, kappa=%s, beta=%s' % (n, k, be), ok and v < -1, '%s = %.6f' % (v, v))
    INFO['rational_kappa_variants'] = rat
    w = load('m7_witness_n10_rational.json'); n = 10; A = [[[Fr(z, w['denominator']) for z in r] for r in a] for a in w['integer_matrices']]
    T = [[sum(A[j][a][b] for j in range(n)) for b in range(n)] for a in range(n)]; off = T[0][1]; dg = T[0][0]
    st = all(T[a][b] == (dg if a == b else off) for a in range(n) for b in range(n)); lam = max(dg-off, dg+9*off)/n
    ps = [psd_ldl(a) for a in A]; v, _ = exact_rayleigh(A, 7, [1]*n, mode='tuple'); ratio = -v/lam**7
    check('A2.1 (7,10) step-10 file: symmetric PSD, sum = %s I + %s J, lambda_max(sum/10) = %s, all 604800 tuples' % (dg-off, off, lam),
          st and all(p[0] for p in ps) and all(a[i][j] == a[j][i] for a in A for i in range(10) for j in range(10)) and ratio > 1 and ratio == Fr(w['ratio']), '-<u,Wu>/lambda^7 = %s = %.6f' % (ratio, ratio))
    INFO['step10_n10'] = dict(sum_diag=str(dg), sum_off=str(off), lam=str(lam), W_u=str(v), ratio=str(ratio), ranks=sorted({p[1] for p in ps}))
    for n in (7, 8):
        w = load('m7_witness_upper_n%d.json' % n); A = [[[Fr(z) for z in r] for r in a] for a in w['integer_matrices']]; d = w['dim']; B = Fr(w['sum_bound'])
        T = [[B*int(a == b)-sum(A[j][a][b] for j in range(n)) for b in range(d)] for a in range(d)]
        sy = all(a[i][j] == a[j][i] for a in A for i in range(d) for j in range(d)); ps = [psd_ldl(a) for a in A]; v, _ = exact_rayleigh(A, 7, w['test_vector'], mode='tuple')
        v2, _ = exact_rayleigh(A, 7, w['test_vector'], mode='subset'); ratio = v/(B/n)**7
        AF = np.array(w['integer_matrices'], float); ub = np.linalg.eigvalsh(AF.sum(0))[-1]; WF = dp_sum(AF*n/ub, 7)/falling(n, 7)
        check('A2.2 (7,%d) upper file: n=%d matrices, symmetric PSD, bound*I - sum >= 0, all %d tuples' % (n, len(A), falling(n, 7)),
              sy and all(p[0] for p in ps) and pivots_pos(T) and v == v2 and ratio > 1 and len(A) == n, 'exact ratio >= %.8f; float lambda_max ratio %.8f' % (ratio, np.linalg.eigvalsh((WF+WF.T)/2)[-1]))
        INFO['upper_n%d' % n] = dict(ratio_exact=str(ratio), ratio=float(ratio), ranks=[p[1] for p in ps])
    # simple witnesses: spin-1 octahedron at (6,6) (entries a + b i), padded with the identity
    R6 = []; I6 = []
    for ax in range(3):
        p, q = [t for t in range(3) if t != ax]
        for s in (1, -1):                                     # (3/2) w w*, w = e_p + s i e_q
            r = [[Fr(0)]*3 for _ in range(3)]; im = [[Fr(0)]*3 for _ in range(3)]
            r[p][p] = r[q][q] = Fr(3, 2); im[p][q] = Fr(-3*s, 2); im[q][p] = Fr(3*s, 2); R6.append(r); I6.append(im)
    one = [[Fr(int(a == b)) for b in range(3)] for a in range(3)]; zer = [[Fr(0)]*3 for _ in range(3)]
    sm = all(sum(a[i][j] for a in R6) == 6*int(i == j) and sum(a[i][j] for a in I6) == 0 for i in range(3) for j in range(3)); vals = []
    for pad in (0, 1, 2):
        vals.append([exact_rayleigh(R6+[one]*pad, 6+pad, e, I6+[zer]*pad, Fr(-1), 'tuple') for e in ([1, 0, 0], [0, 1, 0], [0, 0, 1])])
    check('A2.2 extra: spin-1 octahedron W = 81/80 at (6,6); adding I gives 81/80 at (7,7) and (8,8), d = 3', sm and all(t == (Fr(81, 80), 0) for v in vals for t in v))
    # Fano frame: v_j = (w^(jf)), f in {1,2,4} = {0,1,3} + 1 (same matrices); <v_i,v_j> = eta or conj(eta); trace of W by all 5040 permutations in Z[eta], eta^2 = -eta - 2
    qr = {1, 2, 4}; tr = [0, 0]
    for p in itertools.permutations(range(7)):
        x, y = 1, 0
        for i in range(7):
            if (p[(i+1) % 7]-p[i]) % 7 in qr: x, y = -2*y, x-y               # times eta
            else: x, y = -x+2*y, -x                                         # times conj(eta) = -1-eta
        tr[0] += x; tr[1] += y
    F = {1, 2, 4}; inv = any({(2*f+t) % 7 for f in F} == F for t in range(7)); wq = np.exp(2j*np.pi/7)
    et = sum(wq**f for f in F); ok = all(abs(sum(wq**(f*r) for f in F)-(et if r in qr else et.conjugate())) < 1e-12 for r in range(1, 7)) and abs(et**2+et+2) < 1e-12
    check('A2.2 extra: Fano frame (7,7), d = 3, W = (437/360) I exactly', ok and inv and tr[1] == 0 and Fr(tr[0], 3*5040) == Fr(437, 360), Fr(tr[0], 3*5040))


# ================================================================ Audit 3
def audit3():
    n, b, k, t = sp.symbols('n beta kappa t', positive=True); K2 = (1+b*(n-2))/(n-1); z = lambda e: sp.simplify(sp.together(e)) == 0
    # Lemma 1: action on u and w_S, |S| = l, j not in S; averaging over the last letter
    l, ga, gb = sp.symbols('l a b_')
    # A_j u = u + kappa sqrt(n) z_j ;  A_j w_S = (1-beta) w_S - l beta z_j - kappa l/sqrt(n) u.   avg over j: z_j -> w/(l+1), w_S -> l w/(l+1)
    a1 = ga-k*l/sp.sqrt(n)*gb; b1 = ((1-b)*l*gb-l*b*gb+k*sp.sqrt(n)*ga)/(l+1); d0 = l*gb/sp.sqrt(n); d1 = (l+1)*b1/sp.sqrt(n)
    ok = z(a1-(ga-k*d0)) and z(d1-(k*ga+(1-2*b)*d0))
    for N in (3, 5, 8):                                                      # the two action formulas on explicit vectors
        bb = Fr(1, 7); R, S = family(N, bb, None); zz = [[Fr(int(i == j))-Fr(1, N) for i in range(N)] for j in range(N)]
        for L in range(1, N):
            w = [sum(zz[j][i] for j in range(L)) for i in range(N)]
            ok &= all(sum(R[L][i][q]*w[q] for q in range(N)) == (1-bb)*w[i]-L*bb*zz[L][i] and sum(S[L][i][q]*w[q] for q in range(N)) == -Fr(L, N) and
                      sum(R[L][i]) == 1 and sum(S[L][i]) == N*zz[L][i] for i in range(N))
    Mt = sp.Matrix([[1, -k], [k, 1-2*b]]); ch = sp.expand((t*sp.eye(2)-Mt).det()-(t**2-(2-2*b)*t+(1-2*b+k**2))) == 0
    check('A3.1 Lemma 1: state recursion gives M = [[1,-k],[k,1-2b]], characteristic polynomial gives the recurrence, c_0 = c_1 = 1', ok and ch and Mt[0, 0] == 1)
    for m, N, be in ((5, 5, Fr(1, 10)), (6, 7, Fr(1, 9)), (6, 8, Fr(1, 12)), (7, 10, Fr(1, 16))):
        k2 = (1+be*(N-2))/(N-1); R, S = family(N, be, k2); v, r = exact_rayleigh(R, m, [1]*N, S, k2, 'tuple')
        check('A3.1 (%d,%d) beta=%s: explicit product of matrices over all %d tuples = recurrence' % (m, N, be, falling(N, m)), v == c_rec(m, be, k2) == c_mat(m, be, k2) and r == 0 and fam_psd(N, be, k2), '%s = %.6f' % (v, v))
    # PSD and sum
    zz = (n-1)/n; e11 = 1-b+b*n*zz; e01 = K2*n*zz
    ok = z(e11-(1+b*(n-2))) and z(e01-(1+b*(n-2))) and sp.simplify(1*e11-e01) == 0
    check('A3.2 2x2 block has trace 2+beta(n-2), det 0; complement (1-beta)I; valid for -1/(n-2) <= beta <= 1 (report range is a subset)', ok)
    check('A3.2 sum A_j = nI and PSD exactly for sampled beta in the interval, n = 3..9',
          all(fam_psd(N, be, (1+be*(N-2))/(N-1)) for N in range(3, 10) for be in (Fr(-9, 10*(N-1)), Fr(0), Fr(9, 10*N), Fr(1, N), Fr(1, 2))))
    # closed form
    rho2 = n*(1-b)/(n-1); om2 = (1-b)*(b+1/(n-1)); sn2 = (1+b*(n-1))/n
    ok = z(1-2*b+K2-rho2) and z(rho2-(1-b)**2-om2) and z(om2/rho2-sn2) and z(1-sn2-(1-b)**2/rho2) and z(sp.diff(sn2, b)-(n-1)/n) and z(sn2.subs(b, -1/(n-1))) and z(sn2.subs(b, 1/n)-(2*n-1)/n**2) and z(rho2.subs(b, 1/n)-1) and z(sp.diff(rho2, b)+n/(n-1))
    check('A3.3 closed form: rho^2, omega^2, sin^2 phi, cos phi = (1-beta)/rho > 0, phi increasing from 0 to s_n, rho > 1 iff beta < 1/n', ok)
    ok = z(1-(2*n-1)/n**2-((n-1)/n)**2) and z((b**2/om2).subs(b, 1/n)-1/(2*n-1))
    check('A3.3 simplification: s_n = arccos(1-1/n); at beta = 1/n: kappa^2 = 2/n, det = 1, c_m = cos((m-1/2)s)/cos(s/2)', ok and z(K2.subs(b, 1/n)-2/n) and
          all(abs(float(c_rec(m, Fr(1, N), Fr(2, N)))-math.cos((m-.5)*math.acos(1-1/N))/math.cos(math.acos(1-1/N)/2)) < 1e-9 for N in range(3, 40) for m in range(2, N+1)))
    err = 0
    for N in (5, 9, 14, 23):
        for q in range(1, 20):
            be = -1/(N-1)+q*(1/N+1/(N-1))/20; r = math.sqrt(N*(1-be)/(N-1)); o = math.sqrt((1-be)*(be+1/(N-1))); ph = math.asin(math.sqrt((1+be*(N-1))/N))
            for m in range(2, N+1): f = Fr(be); err = max(err, abs(float(c_rec(m, f, (1+f*(N-2))/(N-1)))-r**m*(math.cos(m*ph)+be/o*math.sin(m*ph))))
    check('A3.3 closed form against the exact recurrence', err < 1e-9, '%.1e' % err)
    # IVT conclusion made explicit: exact rational beta with |c_m| > 1 for every (m,n) with m s_n > j pi
    def witness(m, N, j):
        s2 = math.sin(j*math.pi/m)**2; b0 = (N*s2-1)/(N-1)
        for d in (10**4, 10**7, 10**12):
            for sh in (0, -1, 1, -2, 2):
                be = Fr(round(b0*d)+sh, d)
                if Fr(-1, N-1) < be < Fr(1, N) and (-1)**j*c_rec(m, be, (1+be*(N-2))/(N-1)) > 1: return be
        return None
    tab = {}
    for j, ms, C in ((1, range(5, 31), 2/math.pi**2), (2, range(20, 41), 1/(2*math.pi**2))):
        ok = ok2 = ok3 = True; rows = {}
        for m in ms:
            N = m
            while True:
                h, hit = half_turns(m, N)
                if h < j or (hit and h == j): break
                ok2 &= witness(m, N, j) is not None; N += 1
            Rj = 1/(1-math.cos(j*math.pi/m)); lam = (m*m+m*math.sqrt(m*m-j*j*math.pi**2))/(j*math.pi)**2
            ok &= N > m and N > max(m, lam) and lam >= C*m*m-1 and N > C*m*m-1; ok3 &= N >= Rj > C*m*m and N == math.ceil(Rj-1e-9)
            rows[m] = [N, round(Rj, 4), round(lam, 4), round(C*m*m-1, 4)]
        side = 'lower' if j == 1 else 'upper'; tab[side] = rows
        check('A3.3 corollary %s, m = %d..%d: every n in [m, bound] fails (exact half-turn count)' % (side, ms[0], ms[-1]), ok)
        check('A3.3 %s: explicit rational beta in (-1/(n-1),1/n) with |c_m| > 1 for every one of these (m,n)' % side, ok2)
        check('A3.3 %s sharper form: fails iff-criterion n < 1/(1-cos(%s/m)), which is > C m^2 (the -1 is not needed)' % (side, 'pi' if j == 1 else '2pi'), ok3)
    INFO['corollary_rows [first n not covered, 1/(1-cos), report bound, C m^2 - 1]'] = tab
    M, p = sp.symbols('m p', positive=True); up = (M**2+M*sp.sqrt(M**2-p**2))/p**2; lo = (M**2-M*sp.sqrt(M**2-p**2))/p**2
    ok = z(sp.expand(up*lo)-M**2/p**2) and z(sp.expand(up+lo)-2*M**2/p**2) and z(sp.simplify(up-(2*M**2/p**2-1)-sp.sqrt(M**2-p**2)*(M-sp.sqrt(M**2-p**2))/p**2))
    # up*lo = m^2/p^2 and up >= m^2/p^2 give lo <= 1; up/m = (m+sqrt(m^2-p^2))/p^2 is increasing in m; up(6) >= 6 (p=pi), up(21) >= 21 (p=2pi)
    q = lambda m, p: (m*m+m*math.sqrt(m*m-p*p))/p**2
    check('A3.3 corollary algebra: roots of p^2 n^2 - 2 m^2 n + m^2, lower root <= 1, upper root >= 2m^2/p^2 - 1, and >= m from m = 6 / m = 21', ok and q(6, math.pi) > 6 and q(21, 2*math.pi) > 21 and q(5, math.pi) < 5 and q(20, 2*math.pi) < 20,
          'at m=5 (%.4f) and m=20 (%.4f) the root is below m: the diagonal needs the exact criterion' % (q(5, math.pi), q(20, 2*math.pi)))
    z5 = complex(4, 3)**5
    check('A3.3 edge m = n = 5: (4+3i)^5 = -3116-237i, one half turn', z5 == complex(-3116, -237) and half_turns(5, 5) == (1, False) and half_turns(4, 5)[0] == 0)
    check('A3.3 edge m = n = 20 upper: two half turns; m = n = 19 has only one', half_turns(20, 20) == (2, False) and half_turns(19, 19)[0] == 1)
    b5, b20 = witness(5, 5, 1), witness(20, 20, 2)
    check('A3.3 edge witnesses', b5 is not None and b20 is not None, 'beta=%s: c_5=%.6f; beta=%s: c_20=%.6f' % (b5, c_rec(5, b5, (1+3*b5)/4), b20, c_rec(20, b20, (1+18*b20)/19)))
    dg = all(half_turns(m, m)[0] >= 1 for m in range(5, 301)) and all(half_turns(m, m)[0] >= 2 for m in range(20, 301))
    check('A3.3 diagonal n = m: lower for m = 5..300, upper for m = 20..300 (exact); m sqrt(2/m) increasing covers the rest', dg)


def audit3_witnesses():
    W = [(6, 8, Fr(1, 12), Fr(3, 14), Fr(-294151, 296352)), (7, 10, Fr(1, 16), Fr(1, 6), Fr(-1859375, 1769472)), (8, 13, Fr(1, 22), Fr(1, 8), Fr(-7518028007, 7256313856)),
         (9, 17, Fr(1, 20), Fr(7, 64), None), (10, 21, Fr(1, 25), Fr(11, 125), Fr(-19103419735776, 19073486328125))]
    for m, N, be, k2, val in W:
        c = c_rec(m, be, k2); e = equivariant_rayleigh(N, m, be, k2); ok = k2 == (1+be*(N-2))/(N-1) and e == (c, 0) and c == c_mat(m, be, k2) and fam_psd(N, be, k2)
        if val is None: y9 = c*320**9; ok &= y9.denominator == 1; INFO['Y_9'] = str(y9); extra = 'Y_9 = %s; ' % y9
        else: ok &= c == val; extra = ''
        if N <= 17: R, S = family(N, be, k2); a, r = exact_rayleigh(R, m, [1]*N, S, k2, 'subset'); ok &= a == c and r == 0; extra += 'also all index subsets; '
        check('A3.4 (%d,%d) beta=%s kappa^2=%s: PSD, sum = nI, exact value' % (m, N, be, k2), ok and ((c < -1) == (m != 6)), extra+'%s = %.6f' % (c, c))
    s7 = load('step7_verdict.json'); txt = json.dumps(s7); i = txt.find('0.99259'); sdp = float(txt[i:i+12].strip('", }]')) if i >= 0 else None
    check('A3.4 (6,8) distance to the stored float SDP value (not a proof of optimality)', sdp is not None and abs(sdp-294151/296352-0.000017) < 2e-6, sdp)


def audit3_table():
    # thresholds of the family over the whole range of beta, by exact root counts
    B = sp.symbols('B'); thr = {}; ds = {}
    def poly(m, N, sgn):
        c = [sp.Poly(1, B, domain='QQ')]*2; a = sp.Poly(2-2*B, B, domain='QQ'); d = sp.Poly(1-2*B+(1+B*(N-2))*sp.Rational(1, N-1), B, domain='QQ')
        for _ in range(m-1): c.append(a*c[-1]-d*c[-2])
        return c[m]+sgn
    def fails(m, N, sgn):
        """does the family violate the side (sgn=+1: c_m < -1; sgn=-1: c_m > 1)?"""
        P = poly(m, N, sgn); lo, hi = sp.Rational(-1, N-2), sp.Integer(1); F = lambda y: P.eval(y)*sgn
        if F(lo) < 0 or F(hi) < 0: return True
        sq = [f for f, e in P.factor_list()[1] if e % 2]; Q = sp.Poly(1, B, domain='QQ')
        for f in sq: Q *= f
        ends = sum(1 for y in (lo, hi) if Q.eval(y) == 0); return Q.count_roots(lo, hi)-ends > 0
    for m, want in ((5, 6), (6, 8), (7, 11), (8, 14), (9, 18), (10, 22)):
        got = [N for N in range(m, want+8) if fails(m, N, 1)]; thr[m] = (max(got)+1, got == list(range(m, want)))
    check('A3 table: thresholds of the family are 6, 8, 11, 14, 18, 22 (root counts, n up to threshold+7)', all(thr[m] == (w, True) for m, w in ((5, 6), (6, 8), (7, 11), (8, 14), (9, 18), (10, 22))), thr)
    big = {}
    for m, lo, hi in ((20, 78, 90), (50, 490, 530)):
        for N in range(lo, hi):
            be = np.linspace(-1/(N-1), 6/N, 60001); k2 = (1+be*(N-2))/(N-1); x, y = np.ones_like(be), np.ones_like(be)
            for _ in range(m-1): x, y = y, (2-2*be)*y-(1-2*be+k2)*x
            if y.min() < -1: big[m] = N+1
    check('A3 table: approximate thresholds m = 20 (83) and m = 50 (510), float scan', abs(big[20]-83) <= 1 and abs(big[50]-510) <= 3, big); INFO['family_float_thresholds'] = big
    for m, w in ((5, 6), (6, 8), (7, 10), (8, 12), (9, 15), (10, 18), (20, 61), (50, 330)): ds[m] = (max(N for N in range(m, 2*w) if desa(m, N) < -1)+1, w)
    check('A3 table: De Sa column', all(a == b for a, b in ds.values()), ds)
    fu = next((m, N) for m in range(2, 40) for N in range(m, m+12) if desa(m, N) > 1)
    check('A3 De Sa first upper violation is at (29,29)', fu == (29, 29), '%.6f' % desa(29, 29))


def audit3_zhong():
    n, b = sp.symbols('n beta', positive=True); K2 = (1+b*(n-2))/(n-1); z = lambda e: sp.simplify(sp.together(e)) == 0
    # comparison with the construction printed in arXiv:2610.04874, section 1.1
    al = 1-b; bz2 = n-1-(n-2)*al
    ok = z(bz2-K2*(n-1)) and z((n-1-bz2)/(n-2)-al)
    # matrix identity on span{u, zhat, rest}: alpha(I-uu-zz)+(u+bz z)(u+bz z)^T versus (1, kappa sqrt(n-1), 1+beta(n-2), 1-beta)
    ok &= z(bz2-(1+b*(n-2)))
    check('NOVELTY the matrices are exactly those of arXiv:2610.04874 eq. (ai): alpha = 1-beta, beta_Z^2 = kappa^2 (n-1)', ok)
    ok = True
    for ell in (1, 2):
        for m in range(2*ell+2, 30):
            for N in range(m, 3*m):
                th = ell*math.pi/(m-1); a_ = N/(N-1)*math.cos(th)**2; be = 1-a_
                if not -1/(N-2) <= be <= 1: continue
                x = y = 1.0; k2 = (1+be*(N-2))/(N-1)
                for _ in range(m-1): x, y = y, (2-2*be)*y-(1-2*be+k2)*x
                e = (-1)**ell*(N/(N-1)*math.cos(th))**(m-1); ok &= abs(y-e) < 1e-7*max(1, abs(e))
    check('NOVELTY that paper already gives failure for n < 1/(1-cos(l pi/(m-1))), i.e. constants 2/pi^2 (lower) and 1/(2 pi^2) (upper)', ok)
    rows = {m: [round(1/(1-math.cos(math.pi/(m-1))), 3), round(1/(1-math.cos(math.pi/m)), 3)] for m in range(5, 12)}
    INFO['zhong_vs_report_lower [1/(1-cos(pi/(m-1))), 1/(1-cos(pi/m))]'] = rows; print('   ', rows)


PARTS = {'a2': (audit2,), 'a3_theorem': (audit3,), 'a3_witnesses': (audit3_witnesses,), 'a3_table': (audit3_table,), 'a3_zhong': (audit3_zhong,), 'a1_basis': (a1_basis,)}
for _s in 'LU':
    PARTS.update({'a1_identity_'+_s: (a1_identity, _s), 'a1_full_'+_s: (a1_full, _s), 'a1_blocks_'+_s: (a1_blocks, _s), 'a1_lean_'+_s: (a1_lean, _s),
                  'a1_frob_%s0' % _s: (a1_frobenius, _s, 0), 'a1_frob_%s1' % _s: (a1_frobenius, _s, 1)})
EXPECTED = 73


def main():
    if sys.argv[1:2] == ['--part']:
        f = PARTS[sys.argv[2]]; f[0](*f[1:]); print('@@'+json.dumps(dict(checks=RES, info=INFO), default=str), flush=True); return 0
    order = sorted(PARTS, key=lambda q: not q.startswith(('a1_frob', 'a1_blocks', 'a1_full', 'a3_w'))); run = {}; allr = {}; bad = []
    while order or run:                                       # at most 10 processes, 2 BLAS threads each
        while order and len(run) < 10:
            q = order.pop(0); run[q] = subprocess.Popen([sys.executable, os.path.abspath(__file__), '--part', q], stdout=open(os.path.join(ROOT, 'm7_probe', 'r1_%s.log' % q), 'w'), stderr=subprocess.STDOUT)
        time.sleep(0.05)
        for q in [q for q in run if run[q].poll() is not None]:
            rc = run.pop(q).returncode
            with open(os.path.join(ROOT, 'm7_probe', 'r1_%s.log' % q)) as h: t = h.read()
            if rc or '@@' not in t: bad.append('part %s crashed (exit %s): %s' % (q, rc, t[-600:])); print(bad[-1], flush=True); continue
            allr[q] = json.loads(t[t.rindex('@@')+2:]); print('-- %-14s done at %.1fs' % (q, time.time()-T0), flush=True)
        if time.time()-T0 > 300: [r.kill() for r in run.values()]; bad.append('timeout'); break
    for q in sorted(allr):
        for r in allr[q]['checks']:
            RES.append(dict(part=q, **r)); print('[%s] %s %s' % ('PASS' if r['ok'] else 'FAIL', r['name'], r['detail']))
            if not r['ok']: bad.append(r['name'])
        INFO.update(allr[q]['info'])
    if len(RES) != EXPECTED: bad.append('expected %d checks, got %d' % (EXPECTED, len(RES)))
    print('%d checks, %d problems, %.1fs' % (len(RES), len(bad), time.time()-T0), bad, flush=True)
    if len(sys.argv) > 1:
        with open(sys.argv[1], 'w') as h: json.dump(dict(checks=RES, info=INFO, failed=bad, seconds=round(time.time()-T0, 1)), h, indent=1)
    return 1 if bad else 0


if __name__ == '__main__': sys.exit(main())
