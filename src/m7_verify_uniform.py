"""INDEPENDENT verifier of the uniform m=7 certificates (imports nothing from the generator).
Input: kernels K_0(u,v), K_1(u,v) as num(x)/prod(1-jx)^e_j, x=1/n (u,v words of length<=3, 'k' = the middle letter's index).
 words : sum_{i=0}^n (SOS with kernel K_i around A_i), A_0=1-sum A_i, equals 1 +- n^7/(n)_7 S_7, coefficient by coefficient, as an identity of rational functions
 psd B : K_X >= 0 on the span of all words for ALL real n>=n0: the isotypic Gram matrices <F_p|K|F_q> are rebuilt here by counting words at
         8 values of N and interpolating (degree<=6, one point spare); written in s=n-n0, every coefficient matrix is PD or PSD-by-block (exact pivots)
 full n: numerical eigenvalues of the complete unreduced kernels on all 1+N+N^2+N^3 words (semantic cross-check)
usage: m7_verify_uniform.py cert.json words | psd BLOCK | full n"""
import sys, json, time
from fractions import Fraction as Fr
from itertools import permutations, product
from math import lcm
t0 = time.time(); C = json.load(open(sys.argv[1])); eps = 1 if C['side'] == 'L' else -1; n0 = C['n0']; ex = C['e']
def norm(u, v):
    m = {}; return tuple(tuple('k' if x == 'k' else m.setdefault(x, len(m)) for x in w) for w in (u, v))
KER = {}
for r in C['kernel']:
    p = [Fr(a) for a in r['num']]
    for a, b in ((r['u'], r['v']), (r['v'], r['u'])):
        k = (r['X'],)+norm(a, b); assert KER.get(k, p) == p; KER[k] = p
def add(p, q, c=1):
    m = max(len(p), len(q)); return [(p[i] if i < len(p) else 0)+c*(q[i] if i < len(q) else 0) for i in range(m)]
def mul(p, q):
    r = [Fr(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i+j] += a*b
    return r
def den(e):
    r = [Fr(1)]
    for j, c in enumerate(e):
        for _ in range(c): r = mul(r, [Fr(1), Fr(-j)])
    return r
def words_():
    Q = den(ex); assert ex[0] == 0 and all(c >= 1 for c in ex[1:7]) and len(ex) == 7 and C["m"] == 7 and n0 > 6; R = [eps*a for a in den([0]+[c-1 for c in ex[1:]]) ]   # n^7/(n)_7 = 1/prod_{j<=6}(1-jx)
    cnt = bad = 0
    def rec(w, k):
        nonlocal cnt, bad
        L = len(w); s = [Fr(0)]
        for i in range(L+1):
            if i <= 3 and L-i <= 3: s = add(s, KER[('A0',)+norm(w[:i][::-1], w[i:])])
            if i < L and i <= 3 and L-i-1 <= 3:
                u, x, v = w[:i][::-1], w[i], w[i+1:]; s = add(s, KER[('A0',)+norm(u, v)], -1); f = lambda z: tuple('k' if y == x else y for y in z); s = add(s, KER[('Ak',)+norm(f(u), f(v))])
        t = Q if L == 0 else (R if w == (0, 1, 2, 3, 4, 5, 6) else [Fr(0)]); cnt += 1; bad += any(add(s, t, -1))
        if L < 7:
            for x in range(k+1): rec(w+(x,), max(k, x+1))
    rec((), 0); print(C['side'], 'word identity: %d word patterns (all of length<=7, no reversal reduction), wrong: %d' % (cnt, bad)); return bad == 0
def pats(D, marked):
    out = []
    for l in range(D+1):
        for w in product((['k'] if marked else [])+list('abc'), repeat=l):
            f = [x for x in dict.fromkeys(w) if x != 'k']
            if f == list('abc')[:len(f)]: out.append(w)
    return out
#  shape -> (column sets, rows below the first) of a fixed tableau
TAB = {'0': ([], []), '1': ([(1, 2)], [(2,)]), '2': ([(1, 3), (2, 4)], [(3, 4)]), '11': ([(1, 2, 3)], [(2,), (3,)]), '3': ([(1, 4), (2, 5), (3, 6)], [(4, 5, 6)]), '21': ([(1, 3, 5), (2, 4)], [(3, 4), (5,)]), '111': ([(1, 2, 3, 4)], [(2,), (3,), (4,)])}
def slots(w, sh):
    s = [x for x in 'abc' if x in w]; r = [len(x) for x in TAB[sh][1]]
    if len(s) < sum(r): return []
    from itertools import combinations
    if len(r) == 0: return [()]
    if len(r) == 1: return [(c,) for c in combinations(s, r[0])]
    if r == [1, 1]: return [((a,), (b,)) for a, b in combinations(s, 2)]
    if r == [2, 1]: return [(('a', 'b'), ('c',)), (('a', 'c'), ('b',))]
    return [(('a',), ('b',), ('c',))]
def sg(p): return (-1)**sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1, len(p)))
def tabl(w, S, sh, N, g):
    """words of phi(g T): slots S carry the lower rows of gT (all orders inside a row), other slots arbitrary distinct"""
    out = []; rows = [[g.get(x, x) for x in r] for r in TAB[sh][1]]
    for ch in product(*[permutations(r) for r in rows]):
        m = {s: l for S_, r in zip(S, ch) for s, l in zip(S_, r)}; fr = [x for x in 'abc' if x in w and x not in m]
        for t in permutations([x for x in range(1, N+1) if x not in m.values()], len(fr)): mm = dict(m); mm.update(zip(fr, t)); out.append(tuple('k' if x == 'k' else mm[x] for x in w))
    return out
def psd(name):
    X, sh = name.split('_'); marked = X == 'Ak'; B = [(w, S) for w in pats(3, marked) for S in slots(w, sh)]; cols, rows = TAB[sh]; G = []
    for ch in product(*[list(permutations(range(len(c)))) for c in cols]):
        g = {}; s = 1
        for c, p in zip(cols, ch): s *= sg(p); g.update({c[i]: c[p[i]] for i in range(len(c))})
        G.append((s, g))
    Ns = list(range(6, 14)); k = len(B); tab = [[{} for _ in range(k)] for _ in range(k)]
    for t, N in enumerate(Ns):
        FQ = []
        for w, S in B:                     # full signed image of the polytabloid
            d = {}
            for s, g in G:
                for u in tabl(w, S, sh, N, g): d[u] = d.get(u, 0)+s
            FQ.append([(u, c) for u, c in d.items() if c])
        for i, (w, S) in enumerate(B):
            L = tabl(w, S, sh, N, {}); mult = 1
            if sh == '0': mult = len(L); L = L[:1]
            # group left words by symmetry fixing the tableau labels 1..6: free labels >6 interchangeable
            grp = {}
            for u in L:
                m = {}; key = tuple(x if x == 'k' or x <= 6 else ('f', m.setdefault(x, len(m))) for x in u); q = grp.setdefault(key, [u, 0]); q[1] += 1
            for j in range(i, k):
                acc = {}
                for u, c in grp.values():
                    for v, z in FQ[j]:
                        m = {}; kk = (tuple('k' if x == 'k' else m.setdefault(x, len(m)) for x in u), tuple('k' if x == 'k' else m.setdefault(x, len(m)) for x in v)); acc[kk] = acc.get(kk, 0)+c*z*mult
                for kk, c in acc.items():
                    if c: tab[i][j].setdefault(kk, [0]*len(Ns))[t] = c
    print('  counted %.1fs' % (time.time()-t0), flush=True)
    sh_ = 1 if marked else 0                                       # N = n - sh_
    # interpolate each count as a polynomial in n on 7 nodes, verify on the 8th
    nodes = [N+sh_ for N in Ns]; basis = []
    for a in range(7):
        p = [Fr(1)]
        for b in range(7):
            if b != a: p = mul(p, [Fr(-nodes[b], nodes[a]-nodes[b]), Fr(1, nodes[a]-nodes[b])])
        basis.append(p)
    ip = {}
    def interp(v):
        v = tuple(v)
        if v not in ip:
            p = [Fr(0)]*7
            for a in range(7):
                if v[a]: p = add(p, basis[a], v[a])
            assert sum(c*nodes[7]**i for i, c in enumerate(p)) == v[7]; ip[v] = p
        return ip[v]
    # row scaling by n^-a_p, a_p = (free letters)-(tableau letters): entries become polynomials in x=1/n
    al = [len(set(w)-{'k'})-sum(len(r) for r in rows) for w, _ in B]; M = [[None]*k for _ in range(k)]
    for i in range(k):
        for j in range(i, k):
            r = [Fr(0)]; d = al[i]+al[j]
            for kk, v in tab[i][j].items():
                q = interp(v); assert not any(q[d+1:]); r = add(r, mul([q[d-m] for m in range(d+1)], KER[(X,)+kk]))
            M[i][j] = M[j][i] = r
    ok = True; idx = list(range(k)); ker = ''
    if C['side'] == 'U' and name == 'Ak_0':                        # exact kernel vector y_w = n^{-|w|}; delete the empty word (y=1)
        for i in range(k):
            s = [Fr(0)]
            for j in range(k): s = add(s, [Fr(0)]*(len(B[j][0])-al[j])+M[i][j])
            ok &= not any(s)
        ker = 'kernel exact: %s' % ok; idx = [i for i in idx if B[i][0] != ()]
    D = max(max([m for m, c in enumerate(M[i][j]) if c] or [0]) for i in idx for j in idx)
    def pd(A):                                                    # fraction-free elimination: pivots = leading principal minors > 0
        L = 1
        for r in A:
            for x in r: L = lcm(L, x.denominator)
        A = [[int(x*L) for x in r] for r in A]; prev = 1; n = len(A)
        for p in range(n):
            if A[p][p] <= 0: return False
            for i in range(p+1, n):
                for j in range(p+1, n): A[i][j] = (A[i][j]*A[p][p]-A[i][p]*A[p][j])//prev
            prev = A[p][p]
        return True
    def piece(lo, hi):                                            # x=(lo+hi t)/(1+t), t in [0,oo]: (1+t)^D M has PD coefficient matrices
        T = []                                                    # T[m] = (lo+hi t)^m (1+t)^(D-m)
        for m in range(D+1):
            q = [Fr(1)]
            for _ in range(m): q = mul(q, [lo, hi])
            for _ in range(D-m): q = mul(q, [Fr(1), Fr(1)])
            T.append(q)
        co = {}
        for i in idx:
            for j in idx:
                if j >= i: co[i, j] = [sum(M[i][j][m]*T[m][d] for m in range(min(D+1, len(M[i][j])))) for d in range(D+1)]
        return all(pd([[co[min(i, j), max(i, j)][d] for j in idx] for i in idx]) for d in range(D+1))
    todo = [(Fr(0), Fr(1, n0), 0)]; done = []; good = True
    while todo and good:
        lo, hi, dep = todo.pop()
        if piece(lo, hi): done.append((str(lo), str(hi)))
        elif dep >= 5: good = False
        else: mid = (lo+hi)/2; todo += [(lo, mid, dep+1), (mid, hi, dep+1)]
    ok &= good; print(C['side'], name, 'size', len(idx), ker, 'degree', D, 'x-intervals with all %d coefficient matrices PD:' % (D+1), done, 'OK' if ok else 'FAIL', '%.1fs' % (time.time()-t0)); return ok
def full(n):
    import numpy as np
    for X in ('A0', 'Ak'):
        N = n if X == 'A0' else n-1; let = list(range(N))+(['k'] if X == 'Ak' else []); W = [w for l in range(4) for w in product(let, repeat=l)]; val = {}; x = Fr(1, n); Q = Fr(1)
        for j, e in enumerate(ex): Q *= (1-j*x)**e
        for key, p in KER.items():
            if key[0] == X: val[key[1:]] = float(sum(a*x**i for i, a in enumerate(p))/Q)
        A = np.empty((len(W), len(W)))
        for i, u in enumerate(W):
            m0 = {}; nu = tuple('k' if a == 'k' else m0.setdefault(a, len(m0)) for a in u)
            for j in range(i, len(W)):
                m = dict(m0); A[i, j] = A[j, i] = val[(nu, tuple('k' if a == 'k' else m.setdefault(a, len(m)) for a in W[j]))]
        e = np.linalg.eigvalsh(A); print(C['side'], 'n', n, X, 'full kernel', A.shape, 'min eig %.3e second %.3e max %.3e' % (e[0], e[1], e[-1]), flush=True)
    return True
r = {'words': words_, 'psd': lambda: psd(sys.argv[3]), 'full': lambda: full(int(sys.argv[3]))}[sys.argv[2]](); print('%.1fs' % (time.time()-t0)); sys.exit(0 if r else 1)
