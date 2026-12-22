"""Generic S_n-reduced NC moment/SOS machinery (words of degree <=3 as multipliers).
Every block entry is an exact integer polynomial in n:  entry[p] = tuple of coefficients (c0,c1,..) of n^0,n^1,...
Entry convention: B_pq = (1/|C(T)|) L(F_p^* X F_q), F_p = sum_{s in C(T)} sgn(s) phi_p(s.T)."""
import os, sys
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1"); os.environ.setdefault("OMP_NUM_THREADS", "1"); os.environ.setdefault("RAYON_NUM_THREADS", "1")
sys.path.insert(0, r"D:\AutoMath\recht_re4\workspace\pylibs")
from itertools import permutations, combinations, product
from functools import lru_cache
from fractions import Fraction as Fr
K = 'k'                                   # the marked letter

def rgs(w):
    d = {}; return tuple(d.setdefault(x, len(d)) for x in w)
def canon(w):
    return min(rgs(w), rgs(tuple(w)[::-1]))

# ---------- integer polynomials in n
def padd(a, b):
    m = max(len(a), len(b)); r = [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0) for i in range(m)]
    while r and r[-1] == 0: r.pop()
    return tuple(r)
def pmul(a, b):
    if not a or not b: return ()
    r = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i+j] += x*y
    while r and r[-1] == 0: r.pop()
    return tuple(r)
def pscale(a, c): return tuple(x*c for x in a) if c else ()
def pev(a, n):
    r = 0
    for c in reversed(a): r = r*n+c
    return r
@lru_cache(None)
def pff(shift, f):                        # (n-shift)(n-shift-1)...  f factors
    r = (1,)
    for j in range(f): r = pmul(r, (-(shift+j), 1))
    return r
def ff(n, k):
    r = 1
    for j in range(k): r = r*(n-j)
    return r

# ---------- bases
def words(D, marked):
    """patterns of degree<=D; letters 0,1,2 = free slots (first-occurrence order), K = marked"""
    out = []
    for l in range(D+1):
        for w in product(([K] if marked else [])+list(range(l)), repeat=l):
            fr = [x for x in w if x != K]
            if rgs(fr) == tuple(fr): out.append(w)
    return out
SHAPES = [(), (1,), (2,), (1, 1), (3,), (2, 1), (1, 1, 1), (4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]
def syt(mu, S):
    """standard Young tableaux of shape mu on the ordered set S, as tuples of rows"""
    out = []
    def rec(i, rows):
        if i == len(S): out.append(tuple(tuple(r) for r in rows)); return
        for r in range(len(mu)):
            if len(rows[r]) < mu[r] and (r == 0 or len(rows[r-1]) > len(rows[r])): rec(i+1, [q+[S[i]] if t == r else q for t, q in enumerate(rows)])
    rec(0, [[] for _ in mu]); return out
def tableau(mu):
    """rows (first row truncated to the columns that matter), and column groups"""
    j = sum(mu); w1 = mu[0] if mu else 0
    first = list(range(1, w1+1)); rows = [first]; nx = w1+1
    for r in mu: rows.append(list(range(nx, nx+r))); nx += r
    cols = [[row[c] for row in rows if len(row) > c] for c in range(w1)]
    return rows, cols
def sgnperm(p):
    s = 1; p = list(p)
    for i in range(len(p)):
        for j in range(i): s *= -1 if p[j] > p[i] else 1
    return s
def colgroup(cols):
    for ps in product(*[list(permutations(range(len(c)))) for c in cols]):
        m = {}; s = 1
        for c, p in zip(cols, ps):
            s *= sgnperm(p)
            for a, b in zip(c, p): m[a] = c[b]
        yield s, m
def basis(D, marked, mu):
    """list of (word, rows of slots)"""
    out = []; j = sum(mu)
    for w in words(D, marked):
        sl = sorted(set(w)-{K})
        if len(sl) < j: continue
        if mu == (): out.append((w, ()))
        elif len(mu) == 1:
            for S in combinations(sl, j): out.append((w, (S,)))
        elif mu == (1, 1):
            for a, b in combinations(sl, 2): out.append((w, ((a,), (b,))))
        elif mu == (2, 1):
            for a, b, c in combinations(sl, 3): out += [(w, ((a, b), (c,))), (w, ((a, c), (b,)))]
        elif j <= 3: a, b, c = sl[:3]; out += [(w, ((a_,), (b_,), (c_,))) for a_, b_, c_ in combinations(sl, 3)]
        else: out += [(w, r) for S in combinations(sl, j) for r in syt(mu, S)]
    return out
def placements(p, rows_labels):
    """the slot->label maps of phi_p(tabloid)"""
    w, S = p
    for pr in product(*[list(permutations(r)) for r in rows_labels]):
        yield {s: l for Sr, r in zip(S, pr) for s, l in zip(Sr, r)}

# ---------- entry evaluation
def middle_terms(X):
    """X -> list of (coef, word in free variables 'm0','m1' (unconstrained) or K)"""
    return {'1': [(1, ())], 'A0': [(1, ()), (-1, ('m0',))], 'Ak': [(1, (K,))],
            '1-T': [(1, ()), (-1, ('m0', 'm1', 'm1', 'm0'))],
            '1-Ak': [(1, ()), (-1, (K,))], '1-Ak2': [(1, ()), (-1, (K, K))]}[X]
def accumulate(d, lw, lm, rw, rm, X, marked, coef):
    """add coef * sum over free slots of L( (lw)^* X rw )"""
    lf = [s for s in dict.fromkeys(lw) if s != K and s not in lm]; rf = [s for s in dict.fromkeys(rw) if s != K and s not in rm]
    C = set(lm.values()) | set(rm.values()); base = (1 if marked else 0)+len(C)
    for cm, mw in middle_terms(X):
        mf = [x for x in dict.fromkeys(mw) if x != K]
        todo = [('l', s) for s in lf]+[('r', s) for s in rf]+[('m', s) for s in mf]
        A = {'l': dict(lm), 'r': dict(rm), 'm': {}}
        def rec(i, fresh):
            if i == len(todo):
                w = tuple(x if x == K else A['l'][x] for x in reversed(lw))+tuple(x if x == K else A['m'][x] for x in mw)+tuple(x if x == K else A['r'][x] for x in rw)
                p = canon(w); d[p] = padd(d.get(p, ()), pscale(pff(base, fresh), coef*cm)); return
            side, s = todo[i]; used = set(A[side].values()) if side != 'm' else set()
            opts = list(C)+['f%d' % j for j in range(fresh)]+([K] if side == 'm' and marked else [])
            for o in opts:
                if o not in used: A[side][s] = o; rec(i+1, fresh)
            A[side][s] = 'f%d' % fresh; rec(i+1, fresh+1); del A[side][s]
        rec(0, 0)
def block(X, D, marked, mu, B=None):
    B = B or basis(D, marked, mu); rows, cols = tableau(mu); T = rows[1:]; G = list(colgroup(cols))
    M = [[None]*len(B) for _ in B]
    for i, p in enumerate(B):
        for j, q in enumerate(B):
            if j < i: continue
            d = {}
            for lm in placements(p, T):
                for s, g in G:
                    for rm in placements(q, [[g[x] for x in r] for r in T]):
                        accumulate(d, p[0], lm, q[0], rm, X, marked, s)
            M[i][j] = M[j][i] = {k: v for k, v in d.items() if v}
    return B, M
def exists(mu, N):
    if mu == (): return N >= 0
    return N-sum(mu) >= mu[0]

# ---------- explicit expansion for concrete n (labels 1..N, marked letter K), for tests / pruning
def explicit(p, mu, N):
    rows, cols = tableau(mu); v = {}
    for s, g in colgroup(cols):
        for m in placements(p, [[g[x] for x in r] for r in rows[1:]]):
            fr = [x for x in dict.fromkeys(p[0]) if x != K and x not in m]; av = [x for x in range(1, N+1) if x not in m.values()]
            for t in permutations(av, len(fr)):
                mm = dict(m); mm.update(zip(fr, t)); w = tuple(x if x == K else mm[x] for x in p[0]); v[w] = v.get(w, 0)+s
    return {k: x for k, x in v.items() if x}
def independent(B, mu, N):
    import numpy as np
    keep = []; vecs = []; idx = {}
    for i, p in enumerate(B):
        v = explicit(p, mu, N)
        for w in v: idx.setdefault(w, len(idx))
        vecs.append(v)
    M = np.zeros((len(B), len(idx)))
    for i, v in enumerate(vecs):
        for w, x in v.items(): M[i, idx[w]] = x
    r = 0
    for i in range(len(B)):
        if np.linalg.matrix_rank(M[keep+[i]]) > r: keep.append(i); r += 1
    return keep

def build(spec):
    """spec: list of (tag, X, D, marked). returns list of (name, X, marked, mu, B, M)"""
    out = []
    for tag, X, D, marked in spec:
        for mu in SHAPES:
            if sum(mu) > D: continue
            B, M = block(X, D, marked, mu)
            if B: out.append((tag+'_'+(''.join(map(str, mu)) or '0'), X, marked, mu, B, M))
    return out
def cached(name, spec):
    import pickle
    f = r'D:\AutoMath\recht_re4\workspace\blocks_%s.pkl' % name
    if os.path.exists(f): return pickle.load(open(f, 'rb'))
    b = build(spec); pickle.dump(b, open(f, 'wb')); return b

def at_n(blocks, n):
    """specialise to concrete n: drop missing irreps, prune dependent basis elements, evaluate coefficients (exact ints/Fractions)"""
    out = []
    for name, X, marked, mu, B, M in blocks:
        N = n-1 if marked else n
        if not exists(mu, N): continue
        I = list(range(len(B)))
        if N < 6: I = independent(B, mu, N)
        if not I: continue
        E = [[{p: pev(c, n) for p, c in M[i][j].items() if len(set(p)) <= n and pev(c, n) != 0} for j in I] for i in I]
        out.append((name, X, [B[i] for i in I], E))
    return out

def solve_moment(blk, n, obj, tol=1e-9, verbose=False, equalities=(), time_limit=60, scale=None):
    """maximise sum obj[p] m(p) s.t. m(())=1, blocks PSD, sum eq[p] m(p) = 0. returns dict"""
    import numpy as np, clarabel
    from scipy import sparse
    fn = float(n)
    pats = sorted({p for _, _, _, E in blk for R in E for d in R for p in d if p != ()} | {p for p in obj if p != ()}, key=lambda p: (len(p), p))
    idx = {p: i for i, p in enumerate(pats)}; sc = {p: (1.0/ff(fn, len(set(p))) if scale is None else scale(p, fn)) for p in pats}
    rows, cols, vals, b, cones, scales = [], [], [], [], [], []; r0 = 0
    for e in equalities:
        for p, c in e.items():
            if p != (): rows.append(r0); cols.append(idx[p]); vals.append(float(c)*sc[p])
        b.append(-float(e.get((), 0))); r0 += 1
    if equalities: cones.append(clarabel.ZeroConeT(len(equalities)))
    for name, X, B, E in blk:
        k = len(B); D = []
        for i in range(k):                # normalise by the size of the coefficients on the scaled variables
            s = max([abs(float(c))*sc.get(p, 1.0) for p, c in E[i][i].items()] or [1.0]); D.append(s**-0.5)
        scales.append(D)
        for j in range(k):
            for i in range(j+1):
                f = D[i]*D[j]*(1.0 if i == j else 2**0.5); const = 0.0
                for p, c in E[i][j].items():
                    if p == (): const += f*float(c)
                    else: rows.append(r0); cols.append(idx[p]); vals.append(-f*float(c)*sc[p])
                b.append(const); r0 += 1
        cones.append(clarabel.PSDTriangleConeT(k))
    A = sparse.csc_matrix((vals, (rows, cols)), shape=(r0, len(pats))); q = np.zeros(len(pats))
    for p, c in obj.items():
        if p != (): q[idx[p]] = -float(c)*sc[p]
    st = clarabel.DefaultSettings(); st.verbose = verbose; st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol; st.max_iter = 200; st.time_limit = float(time_limit); st.max_threads = 1
    sol = clarabel.DefaultSolver(sparse.csc_matrix((len(pats),)*2), q, A, np.array(b), cones, st).solve()
    x = np.array(sol.x); z = np.array(sol.z); s_ = np.array(sol.s); mom = {p: x[i]*sc[p] for p, i in idx.items()}; mom[()] = 1.0
    G = []; r = len(equalities)
    for (name, X, B, E), D in zip(blk, scales):
        k = len(B); g = np.zeros((k, k))
        for j in range(k):
            for i in range(j+1):
                g[i, j] = g[j, i] = (z[r] if i == j else z[r]/2**0.5)*D[i]*D[j]; r += 1
        G.append(g)
    c0 = float(obj.get((), 0))
    return dict(primal=-sol.obj_val+c0, dual=-sol.obj_val_dual+c0, status=str(sol.status), time=sol.solve_time, iters=sol.iterations, mom=mom, G=G, comp=float(abs(z@s_)), rp=sol.r_prim, rd=sol.r_dual)
