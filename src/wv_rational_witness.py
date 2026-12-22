"""Pure-Q counterexamples to the Recht-Re second inequality.  n x n rational symmetric matrices, f=e_j-1/n:
  B_j = I + (g-1)*( J/n + n/(n-1) f f^T ) + q*( 1 f^T + f 1^T ),  g=1+r.   PSD iff g>=0 and g^2 >= (n-1) q^2 (2x2 block on span(1,f)).
Everything is recomputed from the explicit matrices with Fractions: PSD by elimination, E_wr and E_wo by full (subset) summation, no symmetry used.
usage: search k n | verify k n g q [out.json]"""
import sys, json, time
from fractions import Fraction as Fr
from itertools import combinations
t0 = time.time(); mode, k, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
def mats(g, q):
    B = []
    for j in range(n):
        f = [Fr(int(i == j))-Fr(1, n) for i in range(n)]; B.append([[Fr(int(a == b))+(g-1)*(Fr(1, n)+Fr(n, n-1)*f[a]*f[b])+q*(f[a]+f[b]) for b in range(n)] for a in range(n)])
    return B
if mode == 'search':
    import os; os.environ['OPENBLAS_NUM_THREADS'] = '1'; import numpy as np
    def ratio(g, q):      # S_n-symmetric: only representative subsets
        B = [np.array([[float(x) for x in r] for r in m]) for m in mats(g, q)]; X = np.eye(n); Y = np.eye(n); fk = 1.0
        for j in range(1, k+1):
            S = np.zeros((n, n))
            for l in range(j): p = np.arange(n); p[l], p[j-1] = j-1, l; S += B[l]@X[np.ix_(p, p)]@B[l]
            X = S/j; Y = sum(b@Y@b for b in B)/n
        sy = np.zeros((n, n)); u = np.ones(n)/n**.5; return u@X@u/np.linalg.eigvalsh(Y)[-1]
    best = []
    for dq in range(2, 25):
        for a in range(1, dq):
            q = Fr(a, dq)
            if q.denominator != dq: continue
            if not .85 < float(q)*(2*(n-1))**.5 < 1.1: continue
            for dg in range(2, 25):
                for b in range(1, 2*dg):
                    g = Fr(b, dg)
                    if g.denominator == dg and g*g >= (n-1)*q*q and float(g) < 0.8:
                        r = ratio(g, q)
                        if r > 1: best.append((dg*dq, -r, str(g), str(q)))
    best.sort(); print((k, n), len(best), 'hits; smallest:', [(g, q, round(-r, 5)) for _, r, g, q in best[:5]], 'largest ratio:', [(g, q, round(-r, 5)) for _, r, g, q in sorted(best, key=lambda z: z[1])[:3]], '%.1fs' % (time.time()-t0)); sys.exit()
g, q = Fr(sys.argv[4]), Fr(sys.argv[5]); B = mats(g, q); D = 1
from math import lcm
for m in B:
    for r in m:
        for x in r: D = lcm(D, x.denominator)
import os; os.environ['OPENBLAS_NUM_THREADS'] = '1'; import numpy as np
IB = [np.array([[int(x*D) for x in r] for r in m], dtype=object) for m in B]
def psd(M):
    A = [[Fr(x) for x in r] for r in M]; d = len(A)
    for p in range(d):
        if A[p][p] < 0 or (A[p][p] == 0 and any(A[p][s] for s in range(p, d))): return False
        if A[p][p]:
            for i in range(p+1, d):
                c = A[i][p]/A[p][p]
                if c: A[i] = [x-c*y for x, y in zip(A[i], A[p])]
    return True
ok = all(psd(m) for m in IB) and all((m == m.T).all() for m in IB); X = np.array([[int(a == b) for b in range(n)] for a in range(n)], dtype=object); dp = {0: X}; Y = X
for j in range(1, k+1):
    Y = sum(b.dot(Y).dot(b) for b in IB); nd = {}
    for c in combinations(range(n), j): m = sum(1 << i for i in c); nd[m] = sum(IB[i].dot(dp[m ^ (1 << i)]).dot(IB[i]) for i in c)
    dp = nd
S = sum(dp.values()); den = 1
for j in range(k): den *= n-j
wr = lambda M: [[Fr(int(x), n**k*D**(2*k)) for x in r] for r in M]; EWR = wr(Y); EWO = [[Fr(int(x), den*D**(2*k)) for x in r] for r in S]
mu = sum(sum(r) for r in EWO)/n                     # 1^T E_wo 1 / n
# E_wr = a I + b J exactly?  eigenvalues a, a+nb
b = EWR[0][1]; a = EWR[0][0]-b; form = all(EWR[i][j] == (a if i == j else 0)+b for i in range(n) for j in range(n)); lam = max(a, a+n*b)
print((k, n), 'g', g, 'q', q, 'common denominator', D, 'all PSD & symmetric:', ok, ' E_wr = aI+bJ:', form, ' ||E_wr|| = %.8f' % float(lam), ' 1^T E_wo 1/n = %.8f' % float(mu), ' ratio >= %.6f' % float(mu/lam), ' EXACT VIOLATION:', ok and form and mu > lam > 0, '%.1fs' % (time.time()-t0))
if ok and form and mu > lam and len(sys.argv) > 6: json.dump(dict(k=k, n=n, dim=n, field='Q', g=str(g), q=str(q), denominator=D, integer_matrices=[[[int(x) for x in r] for r in m] for m in IB], test_vector=[1]*n, norm_Ewr=str(lam), quotient_Ewo=str(mu), ratio_float=float(mu/lam)), open(sys.argv[6], 'w'))
sys.exit(0 if ok and form and mu > lam else 1)
