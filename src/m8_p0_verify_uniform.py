"""INDEPENDENT verifier of the uniform m = 8 certificates (standard library and numpy; imports nothing from this repository).

Claim L (n >= 14): 1 + n^8/(n)_8 S_8 = SOS.   Claim U (n >= 11): 1 - n^8/(n)_8 S_8 = SOS.   Here S_8 = sum over distinct 8-tuples of A_{i1}...A_{i8}, and
  SOS = sum_{u,v} K0(u,v) u* A_0 v + sum_i sum_{u,v} K1_i(u,v) u* A_i v,   A_0 = 1 - sum A_i,
u, v run over the words of length <= 4 in 1..n without repeated letters, K1_i marks the letter i.  If A_i >= 0 and sum A_i <= 1, then K0, K1 >= 0 give SOS >= 0.
Input: K0, K1 on patterns, as num(x)/prod(1-jx)^e_j, x = 1/n.

words : the identity, coefficient by coefficient, on every word pattern of length <= 9, as an identity of rational functions of n.
psd   : K0, K1 >= 0 for every real n >= n0.  Method (no Young tableaux):
  T_j = functions f of j distinct letters whose sum over each single argument is zero.  Every function on repetition-free words is a sum of lifts
  L_(w,t) f (u) = f(letters of u at the j slots t), f in T_j, j <= 4.  For invariant K the pairing of a T_i-lift and a T_j-lift vanishes for i != j, and for i = j only
  the terms in which the arguments of f and g are matched completely survive.  Moebius inversion over partial matchings gives the entry
     B_j[(w,t),(w',t')] = sum_{m subset of [j]} (-1)^(j-|m|) c(m),   c(m) = sum of K(u,v) over all u, v whose labelled letters agree exactly at m.
  With all orderings t of the slots this is the form on the regular representation of S_j, which contains every type.  So B_j >= 0 for j = 0..4 suffices (N >= 8 letters).
  B_j is a polynomial matrix in x after scaling.  With x = (lo + hi t)/(1 + t) all coefficient matrices in t are shown positive definite by exact LDL^T.
  For U and j = 0 the vector y_w = n^-|w| is an exact kernel vector; the row and column of the empty word are then removed.
spectrum : n = 9, the eigenvalues of the complete kernels on all 3610 words are the generalised eigenvalues of the pairs (B_j, Gram matrix).
random   : the matrix identity on random complex PSD tuples at n = 8, 9, 11, both sides computed from scratch.
controls : a changed entry is rejected; the exact kernels are not PSD at n0 - 1.
witness  : exact rational matrices with W_8 < -1 for n = 8..13 and W_8 > 1 for n = 8, 9, 10.
usage: m8_p0_verify_uniform.py            (all jobs in parallel, writes workspace/m8_p0_verify.json)"""
import json, os, sys, time
for _v in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS'): os.environ.setdefault(_v, '2')
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Fr
from itertools import combinations, permutations, product
from math import comb, lcm
import numpy as np
WS = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'workspace')
MAXLEN, DEG = 4, 8

# ---------------------------------------------------------------- polynomials in x (integer coefficient lists)
def add(p, q, c=1):
    r = [0]*max(len(p), len(q))
    for i, a in enumerate(p): r[i] = a
    for i, a in enumerate(q): r[i] += c*a
    return r
def mul(p, q):
    r = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q): r[i+j] += a*b
    return r
def lin(e):                                  # prod (1 - j x)^e_j
    r = [1]
    for j, c in enumerate(e):
        for _ in range(c): r = mul(r, [1, -j])
    return r
def zero(p): return not any(p)

# ---------------------------------------------------------------- certificate
def pattern(u, v):
    m = {}; return tuple(tuple('k' if a == 'k' else m.setdefault(a, len(m)) for a in w) for w in (u, v))
class Cert:
    def __init__(S, side, change=None):
        C = json.load(open(os.path.join(WS, 'm8_p0_uniform_cert_%s.json' % side))); assert C['side'] == side and C['m'] == 8
        S.side, S.n0, S.e = side, C['n0'], C['e']; assert S.n0 == {'L': 14, 'U': 11}[side] and len(S.e) == 8 and S.e[0] == 0 and min(S.e[1:]) >= 1
        rows = [(r['X'], tuple(r['u']), tuple(r['v']), [Fr(a) for a in r['num']]) for r in C['kernel']]
        if change is not None: rows[change][3][0] += Fr(1, 10**12)
        S.L = 1
        for r in rows:
            for a in r[3]: S.L = lcm(S.L, a.denominator)
        S.K = {}
        for X, u, v, p in rows:
            assert len(u) <= MAXLEN and len(v) <= MAXLEN and len(set(u)) == len(u) and len(set(v)) == len(v)
            q = [int(a*S.L) for a in p]
            for a, b in ((u, v), (v, u)): z = (X,)+pattern(a, b); assert S.K.get(z, q) == q; S.K[z] = q          # symmetric
        S.Q = [S.L*a for a in lin(S.e)]                                                                              # common denominator, on the same scale
    def val(S, z, x): return Fr(sum(a*x**i for i, a in enumerate(S.K[z])))/sum(a*x**i for i, a in enumerate(S.Q))

def job_words(side, change=None):
    C = Cert(side, change); sg = 1 if side == 'L' else -1; R = [sg*C.L*a for a in lin([0]+[c-1 for c in C.e[1:]])]      # n^8/(n)_8 = 1/prod_{j<=7}(1-jx)
    good = lambda w: len(w) <= MAXLEN and len(set(w)) == len(w); used = set(); cnt = nontriv = bad = 0
    def rec(w, k):
        nonlocal cnt, nontriv, bad
        s = [0]; hit = False
        for i in range(len(w)+1):
            u = w[:i][::-1]
            if good(u) and good(w[i:]): z = ('A0',)+pattern(u, w[i:]); s = add(s, C.K[z]); used.add(z); hit = True
            if i < len(w) and good(u) and good(w[i+1:]):
                v = w[i+1:]; s = add(s, C.K[('A0',)+pattern(u, v)], -1); f = lambda q: tuple('k' if a == w[i] else a for a in q)
                z = ('Ak',)+pattern(f(u), f(v)); s = add(s, C.K[z]); used.add(z); hit = True
        t = C.Q if not w else R if w == tuple(range(8)) else [0]
        cnt += 1; nontriv += hit; bad += not zero(add(s, t, -1))
        if len(w) < 9:
            for a in range(k+1): rec(w+(a,), max(k, a+1))
    rec((), 0); return bad == 0 and used == set(C.K), dict(patterns=cnt, with_terms=nontriv, wrong=bad, all_kernel_entries_used=used == set(C.K))

# ---------------------------------------------------------------- reduction to B_j
def frame(marked, j):
    """(w, t): w a repetition-free pattern (unmarked letters 0,1,.. in order of appearance), t an ordered choice of j unmarked letters"""
    out = []
    for l in range(MAXLEN+1):
        for pos in [None]+(list(range(l)) if marked else []):
            it = iter(range(l)); w = tuple('k' if i == pos else next(it) for i in range(l)); f = l-(pos is not None)
            out += [(w, t) for t in permutations(range(f), j)]
    return out
def matchings(a, b, ban):
    """partial matchings between range(a) and range(b) avoiding ban; as dicts b-letter -> a-letter"""
    def rec(i, used):
        if i == b: yield {}; return
        for r in rec(i+1, used): yield r
        for q in range(a):
            if q not in used and not ban(q, i):
                for r in rec(i+1, used | {q}): yield {**r, i: q}
    return rec(0, frozenset())
def entry(P, Q, j, marked):
    """dict: kernel pattern -> polynomial in x; the row and column are scaled by n^-(number of free letters)"""
    (w, t), (z, s) = P, Q; a, b = len(w)-('k' in w), len(z)-('k' in z); fr = a+b-2*j; mk = int(marked); X = 'Ak' if marked else 'A0'; out = {}
    for M in matchings(a, b, lambda p, q: p in t and q in s and t.index(p) != s.index(q)):   # labelled letters may meet only with the same label
        lab = [r for r in range(j) if M.get(s[r]) == t[r]]
        sign = (-1)**(j-len(lab)); fixed = 2*j-len(lab); free = a+b-len(M)-fixed               # letters still to be chosen, from N - fixed with N = n - mk
        c = [0]*(fr-free)+[sign]
        for i in range(free): c = mul(c, [1, -(mk+fixed+i)])
        key = (X,)+join(w, z, M)
        out[key] = add(out.get(key, [0]), c)
    return {k: c for k, c in out.items() if not zero(c)}
def join(w, z, M): return pattern(tuple('k' if x == 'k' else (0, x) for x in w), tuple('k' if x == 'k' else (0, M[x]) if x in M else (1, x) for x in z))
def reduced(C, marked, j):
    F = frame(marked, j); k = len(F); B = [[None]*k for _ in range(k)]
    for p in range(k):
        for q in range(p, k):
            r = [0]
            for key, c in entry(F[p], F[q], j, marked).items(): r = add(r, mul(c, C.K[key]))
            B[p][q] = B[q][p] = r
    return F, B
def pivots(A):
    """integer symmetric matrix -> list of LDL^T pivots as Fractions, stopping at the first nonpositive one (fraction-free elimination)"""
    A = [list(r) for r in A]; prev = 1; out = []
    for p in range(len(A)):
        out.append(Fr(A[p][p], prev))
        if A[p][p] <= 0: return out
        for i in range(p+1, len(A)):
            for q in range(i, len(A)): A[i][q] = (A[i][q]*A[p][p]-A[p][i]*A[p][q])//prev
        prev = A[p][p]
    return out
def remove_kernel(F, B):
    """U, marked, j = 0: B y = 0 for y_w = n^-|w|; delete the empty word"""
    for r in B:
        s = [0]
        for (w, _), c in zip(F, r): s = add(s, [0]*(len(w)-(len(w)-('k' in w)))+c)         # the column is already scaled by n^-(unmarked letters)
        if not zero(s): return None
    I = [i for i, (w, _) in enumerate(F) if w]; assert len(I) == len(F)-1
    return [[B[p][q] for q in I] for p in I]
def job_psd(side, marked, j):
    C = Cert(side); F, B = reduced(C, marked, j); ker = None
    assert all(1-i*Fr(1, C.n0) > 0 for i in range(8))                                         # the common denominator is positive on [0, 1/n0]
    if side == 'U' and marked and j == 0:
        B = remove_kernel(F, B); ker = B is not None
        if not ker: return False, dict(kernel=False)
    k = len(B); D = max(max([i for i, a in enumerate(p) if a] or [0]) for r in B for p in r)
    def piece(lo, hi):
        d = lcm(lo.denominator, hi.denominator); a, b = int(lo*d), int(hi*d); T = []
        for m in range(D+1):
            q = [1]
            for _ in range(m): q = mul(q, [a, b])
            for _ in range(D-m): q = mul(q, [d, d])
            T.append(q)
        mn = None
        for c in range(D+1):
            G = [[0]*k for _ in range(k)]
            for p in range(k):
                for q in range(p, k): G[p][q] = G[q][p] = sum(v*T[m][c] for m, v in enumerate(B[p][q][:D+1]) if v)
            pv = pivots(G)
            if pv[-1] <= 0: return None
            r = min(float(v/G[i][i]) for i, v in enumerate(pv)); mn = r if mn is None else min(mn, r)
        return mn
    todo, done = [(Fr(0), Fr(1, C.n0))], []
    while todo:
        lo, hi = todo.pop(); r = piece(lo, hi)
        if r is not None: done.append((str(lo), str(hi), r))
        elif hi-lo < Fr(1, 100*C.n0): return False, dict(size=k, degree=D, failed_near=str(lo))
        else: mid = (lo+hi)/2; todo += [(lo, mid), (mid, hi)]
    return True, dict(size=k, degree=D, intervals_in_x=len(done), smallest_relative_pivot=min(r[2] for r in done), kernel_vector_exact=ker)

# ---------------------------------------------------------------- numerical cross-checks on the complete kernels
def allwords(n): return [np.array(list(permutations(range(n), l)), dtype=np.int8).reshape(int(np.prod([n-i for i in range(l)])), l) for l in range(MAXLEN+1)]
def full_block(C, X, U, V, mark, tab):
    """matrix K(u,v) for all rows u of U and v of V; the marked letter is `mark` (None for A0)"""
    a, b = U.shape[1], V.shape[1]; code = np.zeros((len(U), len(V)), dtype=np.int32)
    for i in range(a):
        for q in range(b): code |= (U[:, i, None] == V[None, :, q]).astype(np.int32) << (4*i+q)
    if mark is not None:                                                                         # position of the mark in u and v (0 = absent)
        pu = ((U == mark)*np.arange(1, a+1)).sum(1).astype(np.int32); pv = ((V == mark)*np.arange(1, b+1)).sum(1).astype(np.int32)
        code |= (pu[:, None] << 16) | (pv[None, :] << 19)
    lut = np.zeros(1 << 22)
    for c in np.unique(code):
        c = int(c)
        if (a, b, X, c) not in tab:
            pu, pv = (c >> 16) & 7, (c >> 19) & 7; u = ['k' if i+1 == pu else (0, i) for i in range(a)]; v = []
            for q in range(b): m = [i for i in range(a) if c >> (4*i+q) & 1]; v.append('k' if q+1 == pv else (0, m[0]) if m else (1, q))
            tab[a, b, X, c] = float(C.val((X,)+pattern(tuple(u), tuple(v)), tab['x']))
        lut[c] = tab[a, b, X, c]
    return lut[code]
def job_spectrum(side, marked, n=9):
    C = Cert(side); X = 'Ak' if marked else 'A0'; mark = n-1 if marked else None; tab = {'x': Fr(1, n)}; W = allwords(n)
    M = np.block([[full_block(C, X, U, V, mark, tab) for V in W] for U in W]); full = np.linalg.eigvalsh(M); s = abs(full).max(); red = []
    class One: pass
    for j in range(MAXLEN+1):
        F, B = reduced(C, marked, j); x = Fr(1, n); q = sum(a*x**i for i, a in enumerate(C.Q)); ev = lambda p: float(sum(a*x**i for i, a in enumerate(p)))
        G = One(); keys = {z for P in F for R in F for z in entry(P, R, j, marked)}; G.K = {z: [int(z[1] == z[2])] for z in keys}; _, I = reduced(G, marked, j)   # Gram matrix: kernel delta(u,v)
        H = np.array([[ev(p)/float(q) for p in r] for r in B]); N = np.array([[ev(p) for p in r] for r in I]); d = np.diag(N)**-.5; H, N = H*d*d[:, None], N*d*d[:, None]
        Li = np.linalg.inv(np.linalg.cholesky(N)); red += list(np.linalg.eigvalsh(Li@H@Li.T))
    red = np.array(red); far = max(abs(full[:, None]-red[None]).min(1).max(), abs(full[:, None]-red[None]).min(0).max())/s
    return bool(far < 1e-9), dict(n=n, words=len(M), hausdorff_distance_over_norm=float(far), min_eig=float(full[0]), max_eig=float(full[-1]))
def job_random(side, n, seed, d=3):
    C = Cert(side); rng = np.random.default_rng(seed); G = rng.normal(size=(n, d, d))+1j*rng.normal(size=(n, d, d)); G[: n//2, :, 1:] = 0       # half of them of rank one
    A = G@G.conj().transpose(0, 2, 1); A /= np.linalg.eigvalsh(A.sum(0))[-1]*(1+0.2*(seed % 2)); one = np.eye(d); W = allwords(n)
    dp = {0: one.astype(complex)}
    for _ in range(DEG):
        nd = {}
        for S, m in dp.items():
            for i in range(n):
                if not S >> i & 1: t = S | 1 << i; nd[t] = nd.get(t, 0)+m@A[i]
        dp = nd
    f = 1.0
    for i in range(DEG): f *= n/(n-i)
    left = one+(1 if side == 'L' else -1)*f*sum(dp.values())
    def prods(A):
        out = []
        for U in W:
            P = np.broadcast_to(one.astype(complex), (len(U), d, d))
            for i in range(U.shape[1]): P = P@A[U[:, i]]
            out.append(P)
        return out
    right = np.zeros((d, d), complex); tab = {'x': Fr(1, n)}; jobs = [('A0', None, [(one-A.sum(0), prods(A))])]
    sw = []
    for i in range(n): p = list(range(n)); p[i], p[-1] = p[-1], p[i]; Ai = A[p]; sw.append((Ai[-1], prods(Ai)))                              # K1_i is K1_(n-1) after exchanging i and n-1
    jobs.append(('Ak', n-1, sw))
    for X, mark, L in jobs:
        for a, U in enumerate(W):
            for b, V in enumerate(W):
                for c in range(0, len(U), 1000):
                    K = full_block(C, X, U[c:c+1000], V, mark, tab)
                    for M, P in L: right += np.einsum('uba,ubc->ac', P[a][c:c+1000].conj(), np.tensordot(K, M@P[b], 1))
    r = float(abs(left-right).max()); return r < 1e-12, dict(n=n, d=d, residual=r, lambda_min=float(np.linalg.eigvalsh(left)[0]))

# ---------------------------------------------------------------- controls and witnesses
def job_below(side):
    """at n0 - 1 the same kernels are not PSD: some B_j has a negative exact pivot"""
    C = Cert(side); n = C.n0-1; x = Fr(1, n); rep = {}
    for marked in (False, True):
        for j in range(MAXLEN+1):
            F, B = reduced(C, marked, j)
            if side == 'U' and marked and j == 0: B = remove_kernel(F, B)
            D = max(len(p) for r in B for p in r); pv = pivots([[sum(a*n**(D-i) for i, a in enumerate(p)) for p in r] for r in B])
            if pv[-1] < 0: rep['%s j=%d' % ('A_k' if marked else 'A_0', j)] = 'negative pivot at position %d of %d' % (len(pv), len(B))
    return bool(rep), dict(n=n, not_psd=rep)
def job_tamper(side):
    r = [job_words(side, c)[0] for c in (0, 500, 1700)]; return not any(r), dict(accepted_after_change_of_1e_12=r)
def psd_exact(M):
    X = [list(r) for r in M]
    for p in range(len(X)):
        h = X[p][p]
        if h < 0 or (h == 0 and any(X[p][p:])): return False
        if h:
            for i in range(p+1, len(X)):
                if X[i][p]: f = X[i][p]/h; X[i] = [a-f*b if b else a for a, b in zip(X[i], X[p])]
    return True
def job_witness(kind, idx):
    r = json.load(open(os.path.join(WS, 'm8_rational_witnesses.json')))[kind][idx]; n = r['n']; b, k, e = Fr(r['beta']), Fr(r['kappa']), Fr(r['e'])
    pr = list(combinations(range(n), 2)) if e else []; d = n+len(pr); pos = {p: n+i for i, p in enumerate(pr)}; dl = lambda a, c: Fr(int(a == c)); A = []
    for i in range(n):
        z = [dl(i, a)-Fr(1, n) for a in range(n)]; M = [[dl(a, c) for c in range(d)] for a in range(d)]
        for a in range(n):
            for c in range(n): M[a][c] += -b*(dl(a, c)-Fr(1, n))+b*n*z[a]*z[c]+k*(z[a]+z[c])
        for l in range(n):
            if e and l != i:
                q = tuple(sorted((i, l)))
                for p in pr: t = e*(dl(p, q)-Fr(len(set(p) & set(q)), n-2)+Fr(2, (n-1)*(n-2))); M[pos[p]][l] += t; M[l][pos[p]] += t
        A.append(M)
    unital = all(sum(M[a][c] for M in A) == (n if a == c else 0) for a in range(d) for c in range(d)); sym = all(M[a][c] == M[c][a] for M in A for a in range(d) for c in range(a)); psd = all(psd_exact(M) for M in A)
    L = 1
    for M in A:
        for row in M:
            for v in row: L = lcm(L, v.denominator)
    I = [np.array([[int(v*L) for v in row] for row in M], dtype=object) for M in A]; dp = {0: np.array([1]*n+[0]*(d-n), dtype=object)}
    for _ in range(DEG):
        nd = {}
        for S, v in dp.items():
            for i in range(n):
                if not S >> i & 1: t = S | 1 << i; y = I[i].dot(v); nd[t] = nd[t]+y if t in nd else y
        dp = nd
    f = L**DEG
    for i in range(DEG): f *= n-i
    v = [Fr(int(a), f) for a in sum(dp.values())]; lam = v[0]; eig = all(a == lam for a in v[:n]) and not any(v[n:])
    ok = unital and sym and psd and eig and str(lam) == r['value'] and (lam < -1 if kind == 'lower' else lam > 1)
    return ok, dict(n=n, d=d, sum_is_nI=unital, psd_exact=psd, ones_is_eigenvector=eig, value=float(lam), exact=str(lam))

def run(t):
    t0 = time.time(); ok, info = globals()['job_'+t[0]](*t[1:]); return t, bool(ok), info, round(time.time()-t0, 1)
if __name__ == '__main__':
    t0 = time.time(); J = []
    J += [('random', s, n, sd) for s in 'LU' for n, sd in ((11, 5), (9, 3), (9, 4), (8, 1), (8, 2))]
    J += [('psd', s, mk, j) for s in 'LU' for j in (3, 2, 1, 0, 4) for mk in (True, False)]
    J += [('words', s) for s in 'LU']+[('tamper', s) for s in 'LU']+[('below', s) for s in 'LU']+[('spectrum', s, mk) for s in 'LU' for mk in (True, False)]
    J += [('witness', 'lower', i) for i in range(6)]+[('witness', 'upper', i) for i in range(3)]; res = []
    with ProcessPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 10) as ex:
        for t, ok, info, s in ex.map(run, J): res.append(dict(job=' '.join(map(str, t)), ok=ok, seconds=s, **info)); print('PASS' if ok else 'FAIL', *t, info, '%.1fs' % s, flush=True)
    ok = all(r['ok'] for r in res); json.dump(dict(passed=ok, checks=len(res), results=res), open(os.path.join(WS, 'm8_p0_verify.json'), 'w'), indent=1)
    print('RESULT', 'PASS' if ok else 'FAIL', sum(r['ok'] for r in res), 'of', len(res), '%.1fs' % (time.time()-t0)); sys.exit(not ok)
