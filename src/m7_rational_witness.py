"""Rational counterexample to the first Recht-Re inequality at (m,n)=(7,10), dimension 10.
S_10-equivariant family on R^10, u = 1/sqrt(10), f_j = e_j - 1/10, z_j = f_j/|f_j| (sqrt(n-1) = 3 is rational):
  A_j = lam (I - uu' - z_j z_j') + a uu' + c z_j z_j' + b (u z_j' + z_j u').   PSD iff lam, a, c >= 0 and a c >= b^2.
sum A_j = n a uu' + (n lam + (c-lam) n/(n-1)) (I-uu').   ratio = -u' W_7 u / ||sum A_j||^7 * ... in the normalisation ||(1/n) sum A_j|| = 1.
usage: m7_rational_witness.py find maxden out.json | check file.json"""
import sys, json, time
from fractions import Fraction as Fr
from itertools import combinations
t0 = time.time(); n, m = 10, 7
def rec_value(a, b, c, lam, num=Fr):
    """-(n)_7^-1 u' S_7 u by the state recursion: v = p u + sum over used i of x_i z_i ; u'z=0, z_i'z_j = -1/(n-1)"""
    p, x = num(1), []                                 # apply A_{i7}, A_{i6}, ...: each new index is unused
    for _ in range(m):
        s = -sum(x)/(n-1) if x else num(0)            # z_new' (standard part)
        p, new = a*p+b*s, c*s+b*p-lam*s
        x = [lam*y for y in x]+[new]
    return -p
def norm_sum(a, c, lam): return max(a, lam+(c-lam)/(n-1))
def ratio(a, b, c, lam): return rec_value(a, b, c, lam)/norm_sum(a, c, lam)**m
def mats(a, b, c, lam):
    out = []
    for j in range(n):
        f = [Fr(int(i == j))-Fr(1, n) for i in range(n)]
        out.append([[lam*int(x == y)+(a-lam)*Fr(1, n)+(c-lam)*Fr(n, n-1)*f[x]*f[y]+b*Fr(1, 3)*(f[x]+f[y]) for y in range(n)] for x in range(n)])
    return out
if sys.argv[1] == 'find':
    import numpy as np; from scipy.optimize import minimize
    def F(t): c = abs(t[0]); lam = abs(t[1]); b = np.sqrt(c)*np.sin(t[2]); return -rec_value(1., b, c, lam, float)/norm_sum(1., c, lam)**m
    print('De Sa point ratio', ratio(Fr(1), Fr(1), Fr(1), Fr(1)), 'expected 664/729')
    r = min((minimize(F, x0, method='Nelder-Mead', options=dict(xatol=1e-12, fatol=1e-14, maxiter=5000)) for x0 in ([1, 1, 1.5], [2, .8, 1.3], [.5, 1.1, 1.5], [3, .5, 1.2], [1, .5, 1.])), key=lambda r: r.fun)
    c, lam = abs(r.x[0]), abs(r.x[1]); b = np.sqrt(c)*np.sin(r.x[2]); print('float optimum ratio %.8f' % -r.fun, 'a=1 b=%.6f c=%.6f lam=%.6f' % (b, c, lam), 'b^2/c=%.6f  sum on 1-perp: %.6f' % (b*b/c, lam+(c-lam)/(n-1)))
    hits = []
    for D in range(1, int(sys.argv[2])+1):
        rd = lambda v: sorted({Fr(int(v*D)+k, D) for k in (-1, 0, 1, 2)})
        for b_ in rd(b):
            for c_ in rd(c):
                if c_ < b_*b_: continue
                for l_ in rd(lam):
                    if l_ < 0: continue
                    q = ratio(Fr(1), b_, c_, l_)
                    if q > 1: hits.append((D, -q, b_, c_, l_))
        if hits: break
    D, q, b, c, lam = min(hits); a = Fr(1); print('smallest common denominator', D, 'b', b, 'c', c, 'lam', lam, 'ratio', -q, float(-q))
    A = mats(a, b, c, lam); from math import lcm; Q = 1
    for M in A:
        for R in M:
            for x in R: Q = lcm(Q, x.denominator)
    json.dump(dict(m=m, n=n, dim=n, field='Q', a='1', b=str(b), c=str(c), lam=str(lam), denominator=Q, integer_matrices=[[[int(x*Q) for x in R] for R in M] for M in A], test_vector=[1]*n, ratio=str(-q), ratio_float=float(-q)), open(sys.argv[3], 'w'))
else:
    # uses only the integer matrices of the file, plain integer arithmetic, no symmetry and no formula from above
    C = json.load(open(sys.argv[2])); A = C['integer_matrices']; n, m, d, Q = C['n'], C['m'], C['dim'], C['denominator']; R = range(d); x = C['test_vector']
    def psd(M):
        M = [[Fr(v) for v in r] for r in M]
        for p in R:
            if M[p][p] < 0 or (M[p][p] == 0 and any(M[p])): return False
            if M[p][p] == 0: continue
            for i in range(p+1, d):
                q = M[i][p]/M[p][p]; M[i] = [s-q*t if k >= p else s for k, (s, t) in enumerate(zip(M[i], M[p]))]
            for i in range(p+1, d): M[p][i] = Fr(0)
        return True
    sym = all(M[i][j] == M[j][i] for M in A for i in R for j in R); pos = all(psd(M) for M in A)
    assert not psd([[int(i == j)*(1 if i else -1) for j in R] for i in R])
    P = [[sum(M[i][j] for M in A) for j in R] for i in R]
    # sum of A_{i1}...A_{i7} x over all distinct tuples, by subsets (last factor first)
    lev = {(): x}; cnt = {(): 1}
    for k in range(1, m+1):
        new = {}; cn = {}
        for c in combinations(range(n), k):
            v = [0]*d; w = 0
            for i in c:
                q = lev[tuple(y for y in c if y != i)]; w += cnt[tuple(y for y in c if y != i)]; v = [v[r]+sum(s*t for s, t in zip(A[i][r], q)) for r in R]
            new[c] = v; cn[c] = w
        lev, cnt = new, cn
    N = sum(cnt.values()); S = [sum(v[r] for v in lev.values()) for r in R]; quad = Fr(sum(s*t for s, t in zip(x, S)), N*sum(t*t for t in x)*Q**m)      # x' (E_wo) x / x'x
    # ||(1/n) sum A|| <= mu certified by mu I - sum >= 0
    mu = max(Fr(P[0][0]-P[0][1]), Fr(P[0][0]+(d-1)*P[0][1])); bound = psd([[mu*int(i == j)-P[i][j] for j in R] for i in R]) and psd(P); mu = mu/(n*Q)
    viol = -quad > mu**m; print('symmetric', sym, 'PSD', pos, 'distinct tuples', N, 'x\'E_wo x/x\'x =', quad, '=%.8f' % float(quad), ' ||avg|| =', mu, 'certified', bound, ' ratio >= %.8f' % float(-quad/mu**m), 'matches file', str(-quad/mu**m) == C['ratio'], ' EXACT VIOLATION:', sym and pos and bound and viol, '%.1fs' % (time.time()-t0)); sys.exit(not (sym and pos and bound and viol))
