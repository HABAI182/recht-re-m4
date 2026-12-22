"""S_n-reduced moment/NC-SOS SDP for max +-lambda(S_m), A_0..A_n>=0, sum=I, m<=5.
Moment side: L = S_n- and reversal-invariant state on words of length<=5 in A_1..A_n.
Certificate side: c -+ S_m = sum_{i=0}^n G_i^* A_i G_i, G_i of degree <=2.
Block entries are generated for ANY number type n (int, Fraction, sympy symbol)."""
import os, sys
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "workspace", "pylibs"))
from itertools import product

def canon(w):
    def rgs(w):
        d = {}; return tuple(d.setdefault(x, len(d)) for x in w)
    return min(rgs(w), rgs(w[::-1]))

def patterns(maxlen=5):
    out = set()
    for l in range(maxlen + 1):
        for w in product(range(l), repeat=l) if l else [()]:
            out.add(canon(w))
    return sorted(out, key=lambda p: (len(p), p))

def ff(N, k):
    r = 1
    for j in range(k): r = r * (N - j)
    return r

def add(d, w, c):
    k = canon(w); d[k] = d.get(k, 0) + c

def assignments(letters, pool_syms):
    """injective maps of `letters` to pool_syms or fresh symbols"""
    def rec(i, used, cur, fresh):
        if i == len(letters): yield dict(cur), fresh; return
        for s in pool_syms:
            if s not in used:
                cur[letters[i]] = s; yield from rec(i+1, used | {s}, cur, fresh)
        f = 'f%d' % fresh
        cur[letters[i]] = f; yield from rec(i+1, used | {f}, cur, fresh+1)
    yield from rec(0, frozenset(), {}, 0)

def middle(d, u, v, coef, mid, others, N):
    """add coef*L(u^* A_mid v); mid='1' or '0' (A_0 = 1-sum A_i, N letters, `others` already used)"""
    ur = tuple(reversed(u)); v = tuple(v)
    if mid == '1': add(d, ur + ('1',) + v, coef); return
    if mid == 'S': add(d, ur + v, coef); return
    add(d, ur + v, coef)
    for s in others: add(d, ur + (s,) + v, -coef)
    add(d, ur + ('new',) + v, -coef * (N - len(others)))

def build_blocks(n, mids='01', keep=None):
    """list of (name, types, matrix of {pattern: coef})"""
    blocks = []
    for mid in mids:
        N = n - 1 if mid == '1' else n
        T = ['', 'a', 'aa', 'ab'] if mid != '1' else ['', '1', 'a', '11', '1a', 'a1', 'aa', 'ab']
        M = [[None]*len(T) for _ in T]
        for i, U in enumerate(T):
            for j, V in enumerate(T):
                d = {}
                lu = sorted(set(U) - {'1'}); lv = sorted(set(V) - {'1'})
                for mp, fr in assignments(lv, lu):
                    syms = set(lu) | set(mp.values())
                    middle(d, U, [mp.get(c, c) for c in V], ff(N, len(syms)), mid, syms, N)
                M[i][j] = d
        blocks.append(('A%s_triv' % mid, T, M))
        T = ['x', 'xx', 'xy', 'yx'] if mid != '1' else ['x', '1x', 'x1', 'xx', 'xy', 'yx']
        M = [[None]*len(T) for _ in T]
        for i, U in enumerate(T):
            for j, V in enumerate(T):
                d = {}
                # alpha: same marked letter
                yu = ['y'] if 'y' in U else []; yv = ['y'] if 'y' in V else []
                for mp, fr in assignments(yv, yu):
                    v = [mp['y'] if c == 'y' else c for c in V]
                    k = set(yu) | set(mp.values())
                    middle(d, U, v, ff(N-1, len(k)), mid, k | {'x'}, N)
                # beta: marked letters x (u), z (v)
                for yval in (['z', 'y'] if yu else [None]):
                    pool = ['x'] + (['y'] if yval == 'y' else [])
                    for mp, fr in assignments(yv, pool):
                        u = [yval if c == 'y' else c for c in U]
                        v = ['z' if c == 'x' else (mp['y'] if c == 'y' else c) for c in V]
                        k = ({'y'} if yval == 'y' else set()) | (set(mp.values()) - {'x'})
                        middle(d, u, v, -ff(N-2, len(k)), mid, k | {'x', 'z'}, N)
                M[i][j] = d
        blocks.append(('A%s_std' % mid, T, M))
        # two-row Specht vectors (4 letters / 3 letters), n-independent
        sym = {}
        for (p, s) in (('x', 1), ('z', -1)):
            for (q, t) in (('y', 1), ('w', -1)):
                sym[(p, q)] = s*t; sym[(q, p)] = s*t
        anti = {('x','y'):1, ('y','x'):-1, ('y','z'):1, ('z','y'):-1, ('z','x'):1, ('x','z'):-1}
        for nm, vec, need in (('sym2', sym, 4), ('alt2', anti, 3)):
            if isinstance(n, int) and N < need: continue
            d = {}
            letters = set(c for k in vec for c in k)
            for u, cu in vec.items():
                for v, cv in vec.items():
                    middle(d, u, v, cu*cv, mid, letters, N)
            blocks.append(('A%s_%s' % (mid, nm), [nm], [[d]]))
    if keep is not None: blocks = restrict(blocks, keep)
    return blocks

def restrict(blocks, keep):
    out = []
    for name, T, M in blocks:
        K = keep.get(name, [])
        I = [i for i, t in enumerate(T) if t in K or K == 'all']
        if I: out.append((name, [T[i] for i in I], [[M[i][j] for j in I] for i in I]))
    return out

def solve(n, m, sign, verbose=False, blocks=None, fixA0=False, tol=1e-11):
    """maximise sign*L(S_m). returns value, status, moments dict, dual Gram blocks"""
    import numpy as np, clarabel
    from scipy import sparse
    pats = patterns(5)
    blocks = blocks or build_blocks(n)
    # scaled variables z_p = (n)_k y_p  (z = total mass on the pattern)
    pats = [p for p in pats if p != () and len(set(p)) <= n]
    used = set(p for _, _, M in blocks for R in M for d in R for p, c in d.items() if c != 0)
    pats = [p for p in pats if p in used]
    idx = {p: i for i, p in enumerate(pats)}
    sc = {p: 1.0/ff(n, len(set(p))) for p in pats}; sc[()] = 1.0
    rows, cols, vals, b, cones = [], [], [], [], []
    r0 = 0; scales = []
    fn = float(n)
    for name, T, M in blocks:
        k = len(T)
        # orbit normalisation so entries are O(1)
        def w(t):
            N = fn
            if 'triv' in name: return 1.0
            if 'std' in name: return N**0.5
            return N
        D = [w(t) for t in T]
        if name[1] == '1': D = [x*N1 for x, N1 in zip(D, [fn**0.5]*k)]
        scales.append(D)
        for j in range(k):
            for i in range(j+1):
                f = D[i]*D[j]*(1.0 if i == j else 2**0.5)
                const = 0.0
                for p, c in M[i][j].items():
                    if p == (): const += f*float(c); continue
                    if len(set(p)) > n or c == 0: continue
                    rows.append(r0); cols.append(idx[p]); vals.append(-f*float(c)*sc[p])
                b.append(const); r0 += 1
        cones.append(clarabel.PSDTriangleConeT(k))
    A = sparse.csc_matrix((vals, (rows, cols)), shape=(r0, len(pats)))
    q = np.zeros(len(pats)); q[idx[canon(tuple(range(m)))]] = -sign
    st = clarabel.DefaultSettings(); st.verbose = verbose
    st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol; st.max_iter = 300; st.time_limit = 60
    sol = clarabel.DefaultSolver(sparse.csc_matrix((len(pats),)*2), q, A, np.array(b), cones, st).solve()
    x = np.array(sol.x); z = np.array(sol.z)
    mom = {p: x[i]*sc[p] for p, i in idx.items()}; mom[()] = 1.0
    G = []; r = 0
    for (name, T, M), D in zip(blocks, scales):
        k = len(T); g = np.zeros((k, k))
        for j in range(k):
            for i in range(j+1):
                v = z[r]; r += 1
                g[i, j] = g[j, i] = (v if i == j else v/2**0.5)*D[i]*D[j]
        G.append((name, T, g))
    return -sol.obj_val, -sol.obj_val_dual, str(sol.status), mom, G

if __name__ == '__main__':
    from fractions import Fraction
    for m in (2, 3, 4, 5):
        print('m=%d' % m, flush=True)
        for n in ([m] if m > 4 else []) + [k for k in (4,5,6,7,8,10,12,16,20,30,50,100,1000) if k >= m and k != (m if m > 4 else 0)]:
            c = float(Fraction(ff(n, m), n**m)); s = ''
            for sign in (1, -1):
                p, d, stt, _, _ = solve(n, m, sign)
                s += '  %s val=%.9f ratio=%.9f gap=%.1e %s' % ('U' if sign > 0 else 'L', p, p/c, d-p, stt)
            print('n=%4d c=%.9f' % (n, c), s, flush=True)
