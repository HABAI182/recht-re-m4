"""Independent referee of workspace/s24_k2_cert_n38.json.  Imports nothing from this project.  numpy is used only in `dense`.
Claim: with T = sum A_b A_a^2 A_b, P = sum A_a^2, W = T - sum A_a^4, for all real symmetric A_1..A_n:
 n(n-1) - W = sum K0(u,v) u*v + sum_k K_A(u,v;k) u*A_k v + sum K_T(u,v) u*(n^2-T)v + sum K_P(u,v) u*(c n-P)v,   u* = reversed word.
Identity: FORWARD expansion.  Each (oriented joint pattern, inserted letters) is one word pattern with one split position, so it adds K once.
Positivity: words of one type with m distinct letters = functions on injections [m] -> [N].  Z_r = functions on injections [r] -> [N] whose r marginals
vanish.  The orthogonal complement of Z_m is the image of the adjoint marginal maps, so by induction the lifts f(x_J), f in Z_|J|, span everything.
An invariant kernel is a combination of the indicators [x_i = y_phi(i), i in dom phi]; if r > r' some coordinate of f is summed out, so
different r are orthogonal, and for r = r' only bijections s in S_r remain: form = sum_s c_ij(s) <f_i, f_j o s>.  This is an element of Mat x R[S_r];
it is >= 0 in every orthogonal representation if its matrix in the regular representation is >= 0.  Those matrices are tested exactly."""
import sys, os, json, time
os.environ['OPENBLAS_NUM_THREADS'] = '1'
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, lcm
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
PATH = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'workspace', 's24_k2_cert_n38.json')
DEG = {'S0': 4, 'Ak': 3, 'T': 2, 'P': 3}
def ff(n, k):
    r = 1
    for i in range(k): r *= n-i
    return r
def rel(w):
    """relabel by first occurrence; 'k' is kept"""
    d = {}; return tuple('k' if x == 'k' else d.setdefault(x, len(d)) for x in w)
def growth(L, marked=False):
    out = [((), 0)]
    for _ in range(L): out = [(w+(x,), max(m, x+1) if x != 'k' else m) for w, m in out for x in list(range(m+1))+(['k'] if marked else [])]
    return [w for w, _ in out]
def load(D):
    """oriented kernel tables {(u,v) relabelled jointly: value}; an entry given twice with different values, or a missing one, is an error"""
    K = {}
    for name, deg in DEG.items():
        t = {}
        for u, v, x in D['kernels'][name]:
            x = F(x)
            for a, b in ((u, v), (v, u)):
                j = rel(tuple(a)+tuple(b)); key = (j[:len(a)], j[len(a):])
                if t.setdefault(key, x) != x: raise ValueError('conflicting entry %s %s' % (name, key))
        want = {(w[:i], w[i:]) for L in range(2*deg+1) for w in growth(L, name == 'Ak') for i in range(L+1) if i <= deg and L-i <= deg}
        if set(t) != want: raise ValueError('%s: patterns missing or superfluous' % name)
        K[name] = t
    return K
def lemma_k(c, n): return c > 0 and 2*c*c-1 > 0 and (2*c*c-1)**2 >= n
def identity(K, n, c):
    """returns (#patterns, residual patterns)"""
    co = defaultdict(F); rev = lambda u: u[::-1]
    for (u, v), x in K['S0'].items(): co[rel(rev(u)+v)] += x
    for (u, v), x in K['Ak'].items(): co[rel(tuple('K' if z == 'k' else z for z in rev(u)+('k',)+v))] += x
    for (u, v), x in K['T'].items():
        co[rel(rev(u)+v)] += n*n*x; m = len(set(u+v))
        for b in range(m+1):
            for a in range(max(m, b+1)+1): co[rel(rev(u)+(b, a, a, b)+v)] -= x
    for (u, v), x in K['P'].items():
        co[rel(rev(u)+v)] += c*n*x; m = len(set(u+v))
        for a in range(m+1): co[rel(rev(u)+(a, a)+v)] -= x
    allp = [w for L in range(9) for w in growth(L)]; assert set(co) <= set(allp)
    lhs = {(): F(n*(n-1)), (0, 1, 1, 0): F(-1)}
    return allp, [w for w in allp if co[w] != lhs.get(w, 0)]
def matchings(m, q):
    for s in range(min(m, q)+1):
        for a in combinations(range(m), s):
            for b in permutations(range(q), s): yield tuple(zip(a, b))
def joint(p, q, phi):
    """concrete representative: letters of p are 0.., letters of q matched by phi"""
    inv = {b: a for a, b in phi}; j = rel(p+tuple('k' if y == 'k' else inv.get(y, 100+y) for y in q)); return j[:len(p)], j[len(p):]
nl = lambda w: len(set(w)-{'k'})
def level(tab, types, N, r):
    """matrix in Mat x (regular representation of S_r)"""
    idx = [(p, J) for p in types for J in combinations(range(nl(p)), r)]; S = list(permutations(range(r))); C = {}
    for p in types:
        for q in types:
            m, m2 = nl(p), nl(q)
            if min(m, m2) < r: continue
            k = defaultdict(F)
            for phi in matchings(m, m2):
                x = tab[joint(p, q, phi)]
                if not x: continue
                for J in combinations(range(m), r):
                    for J2 in combinations(range(m2), r):
                        psi = tuple((J.index(a), J2.index(b)) for a, b in phi if a in J and b in J2); used = 2*r-len(psi)
                        k[J, J2, psi] += x*ff(N-used, m+m2-len(phi)-used)
            for J in combinations(range(m), r):
                for J2 in combinations(range(m2), r):
                    for s in S: C[p, J, q, J2, s] = sum(((-1)**(r-h)*k.get((J, J2, tuple((i, s[i]) for i in d)), 0) for h in range(r+1) for d in combinations(range(r), h)), F(0))
    # kernel [x_i = y_s(i)]: basis vector (p,J) composed with g: x -> f(x_J o g); <f_i o g, K f_j o h> depends on h^-1 s g
    M = []
    for p, J in idx:
        for g in S:
            row = []
            for q, J2 in idx:
                for h in S:
                    hi = [0]*r
                    for i, y in enumerate(h): hi[y] = i
                    # s with s(g(i)) = h(i):  s = h o g^-1
                    gi = [0]*r
                    for i, y in enumerate(g): gi[y] = i
                    row.append(C[p, J, q, J2, tuple(h[gi[i]] for i in range(r))])
            M.append(row)
    return idx, M
def psd(M):
    """exact symmetric elimination (integers, pivots reported as Fractions); a zero pivot needs a zero row.  Returns (ok, pivots)"""
    n = len(M)
    if any(M[i][j] != M[j][i] for i in range(n) for j in range(i)): return False, []
    den = 1
    for r in M:
        for x in r: den = lcm(den, F(x).denominator)
    A = [[int(x*den) for x in r] for r in M]; prev = 1; piv = []
    for i in range(n):
        p = A[i][i]; piv.append(F(p, prev*den))
        if p < 0: return False, piv
        if p == 0:
            if any(A[i][i:]): return False, piv
            continue
        for j in range(i+1, n):
            a = A[j][i]
            for k in range(j, n): A[j][k] = A[k][j] = (p*A[j][k]-a*A[i][k])//prev
        prev = p
    return True, piv
def block(job):
    D, name, r, n = job; t0 = time.time(); K = load(D)[name]; mk = name == 'Ak'; N = n-mk; types = [w for L in range(DEG[name]+1) for w in growth(L, mk)]
    idx, M = level(K, types, N, r); ok, piv = psd(M)
    gram = {k: F(int(k[0] == k[1])) for k in K}; gk, gp = psd(level(gram, types, N, r)[1])       # K = identity: the lifts are independent
    return name, r, len(idx), len(M), ok, sum(x == 0 for x in piv), gk and all(x > 0 for x in gp), time.time()-t0
def dims(n):
    ok = True; Z = lambda N, r: sum((-1)**(r-j)*comb(r, j)*ff(N, j) for j in range(r+1))
    for name, deg in DEG.items():
        mk = name == 'Ak'; N = n-mk
        for L in range(deg+1): ok &= sum(comb(nl(w), r)*Z(N, r) for w in growth(L, mk) for r in range(nl(w)+1)) == n**L
    return ok
def dense(job):
    """RHS as operators.  Sum over concrete words with tensors indexed by the letters; joint patterns are not concatenated anywhere"""
    import numpy as np
    D, seed, d, kind = job; K = load(D); n = D['n']; c = float(F(D['c'])); g = np.random.default_rng(seed); A = np.zeros((n, d, d))
    for a in range(n):
        B = g.normal(size=(d, d if kind != 'rank1' else 1)); A[a] = B@B.T if kind != 'near1' else np.eye(d)+.1*(B+B.T)/2
    if kind == 'near1': assert min(np.linalg.eigvalsh(x)[0] for x in A) > 0
    fT = lambda A: sum(A[b]@A[a]@A[a]@A[b] for a in range(n) for b in range(n))
    A *= (n*n*(1 if seed % 2 else .7)/np.linalg.eigvalsh(fT(A))[-1])**.25; T = fT(A); P = sum(x@x for x in A); W = sum(A[b]@A[a]@A[a]@A[b] for a in range(n) for b in range(n) if a != b)
    I = np.eye(d); mid = {'S0': I, 'Ak': A, 'T': n*n*I-T, 'P': c*n*I-P}; tot = np.zeros((d, d)); low = {}; cut = np.linalg.eigvalsh(mid['P'])[0]
    for name, deg in DEG.items():
        mk = name == 'Ak'; types = [w for L in range(deg+1) for w in growth(L, mk)]; mar = {}
        for w in types:                                    # tensor X[k?, letters..., d, d] = value of the word, 0 unless the letters are distinct
            m = nl(w); f = int(mk); ax = 'abcdef'[:m+f]; pos = {'k': 'a'}; pos.update({i: ax[i+f] for i in range(m)})
            X = np.broadcast_to(I, (n,)*(m+f)+(d, d)).copy()
            for x in w: X = np.einsum('%syz,%szx->%syx' % (ax, pos[x], ax), X, A)
            for i, j in combinations(range(m+f), 2):
                s = [1]*(m+f+2); s[i] = s[j] = n; X *= (1-np.eye(n)).reshape(s)
            for h in range(m+1):
                for S in combinations(range(m), h): mar[w, S] = X.sum(axis=tuple(i+f for i in range(m) if i not in S))
        G = np.zeros((d, d))
        for p in types:
            for q in types:
                H = np.zeros((d, d)) ; kap = {phi: K[name][joint(p, q, phi)] for phi in matchings(nl(p), nl(q))}
                for phi in kap:
                    al = float(sum((-1)**(len(phi)-s)*kap[e] for s in range(len(phi)+1) for e in combinations(phi, s)))
                    if al == 0: continue
                    dom = tuple(a for a, _ in phi); ran = [b for _, b in phi]; o = sorted(ran); U = mar[p, dom]; V = mar[q, tuple(o)]; f = int(mk)
                    V = np.transpose(V, list(range(f))+[f+o.index(b) for b in ran]+[V.ndim-2, V.ndim-1])
                    V = np.matmul(A.reshape((n,)+(1,)*len(phi)+(d, d)), V) if mk else mid[name]@V
                    H += al*(U.reshape(-1, d).T@V.reshape(-1, d))
                G += H
        low[name] = float(np.linalg.eigvalsh((G+G.T)/2)[0]); tot += G
    err = float(np.linalg.norm(n*(n-1)*I-W-tot, 2)); return seed, d, kind, err, low, float(cut), err < 1e-10 and min(low.values()) >= -1e-10 and cut >= 0
def main():
    t0 = time.time(); D = json.load(open(PATH)); n = D['n']; c = F(D['c']); assert D['k'] == 2 and n == 38 and isinstance(n, int); ok = True
    def say(nm, r, *x):
        nonlocal ok; ok &= bool(r); print('PASS' if r else 'FAIL', nm, *x, '%.0fs' % (time.time()-t0), flush=True)
    say('Lemma K direction: (2c^2-1)^2 >= 38, 2c^2-1 > 0, so c >= sqrt((sqrt38+1)/2)', lemma_k(c, n), 'c-bound %.2e' % (float(c)-((38**.5+1)/2)**.5), 'smaller c rejected:', not lemma_k(c-F(1, 10**7), n))
    with ProcessPoolExecutor(min(8, os.cpu_count())) as ex:
        fb = [ex.submit(block, (D, nm, r, n)) for nm in DEG for r in range(DEG[nm]+1)]
        fd = [ex.submit(dense, (D, s, d, k)) for s, d, k in ((1, 2, 'full'), (2, 3, 'full'), (3, 3, 'rank1'), (4, 2, 'near1'), (5, 4, 'full'), (7, 4, 'rank1'))]
        K = load(D); pats, bad = identity(K, n, c); say('identity on all word patterns', not bad and len(pats) == 5296, len(pats), 'patterns, nonzero residuals', len(bad))
        say('orbit sizes sum to 38^L', all(sum(ff(n, nl(w)) for w in growth(L)) == n**L for L in range(9))); say('levels fill the word space at every length', dims(n))
        e = lambda s: next(x for x in s['kernels']['S0'] if x[0] == [0, 1] and x[1] == [0, 2])
        import copy
        s1 = copy.deepcopy(D); y = e(s1); y[2] = str(-F(y[2])); s2 = copy.deepcopy(D); y = e(s2); y[2] = str(F(y[2])+F(1, 10**15))
        say('control n = 39 rejected', identity(K, 39, c)[1] and not lemma_k(c, 39), 'residuals', len(identity(K, 39, c)[1]), 'cut valid at 39:', lemma_k(c, 39))
        say('control sign flip rejected', identity(load(s1), n, c)[1]); say('control +1e-15 rejected', identity(load(s2), n, c)[1])
        s3 = copy.deepcopy(D); y = next(x for x in s3['kernels']['S0'] if x[0] == [0, 1, 2, 3] == x[1]); y[2] = str(-F(y[2])); fc = ex.submit(block, (s3, 'S0', 4, n))
        for f in fb: r = f.result(); say('PSD %-2s r=%d' % r[:2], r[4] and r[6], '%d lifts, matrix %d, zero pivots %d, Gram > 0: %s, %.0fs' % (r[2], r[3], r[5], r[6], r[7]))
        say('control: sign flip on the diagonal is rejected by the PSD test', not fc.result()[4])
        for f in fd: r = f.result(); say('dense seed %d d=%d %s' % r[:3], r[6], '|LHS-RHS| %.1e' % r[3], 'min eig', {a: '%.2e' % b for a, b in r[4].items()}, 'cn-P >= %.3f' % r[5])
    print('ALL PASS' if ok else 'FAILED', '%.0fs' % (time.time()-t0)); return 0 if ok else 1
if __name__ == '__main__': sys.exit(main())
