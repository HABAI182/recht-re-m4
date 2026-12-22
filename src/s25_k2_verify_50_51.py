"""All 13 ordered-pairs witnesses n = 39..51 in one schema.  (1) exact: check() of s24_k2_pair_referee.py (full vectors, integers);
(2) numeric, written separately: dense d x d matrices T and W from the definition, lam_max(W)/lam_max(T) - (1-1/n);  (3) controls.  usage: none"""
import os; os.environ['OPENBLAS_NUM_THREADS'] = '1'
import sys, json, time
from fractions import Fraction as F
from concurrent.futures import ProcessPoolExecutor
import s24_k2_pair_referee as R
WS = R.WS; path = lambda n: os.path.join(WS, ('s25' if n >= 50 else 's23')+'_k2_witness_n%d.json' % n); get = lambda n: json.load(open(path(n)))
def exact(n): t = time.time(); return n, R.check(n, get(n)), time.time()-t
def control(kind):
    x = get(50); x['mu'] = str(F(x['mu'])*(F(999, 1000) if kind == 'mu low' else F(1001, 1000))); return kind, not R.check(50, x, False)
def dense(n):
    import numpy as np
    from scipy.linalg import eigh
    x = get(n); g = [float(F(z)) for z in x['g']]; w = [float(F(z)) for z in x['w']]; ix = [(p, q) for p in range(n) for q in range(n) if p != q]; p = np.array([i for i, _ in ix]); q = np.array([j for _, j in ix]); B = []
    for a in range(n):
        cols = [np.r_[1., np.where(p == a, g[0], np.where(q == a, g[1], g[2]))]]
        for c in range(n):
            if c == a: continue
            v = np.full(len(ix), w[6]); v[q == c] = w[5]; v[p == c] = w[4]; v[q == a] = w[3]; v[p == a] = w[2]; v[(p == c) & (q == a)] = w[1]; v[(p == a) & (q == c)] = w[0]; cols.append(np.r_[0., v])
        B.append(np.array(cols).T)
    d = len(ix)+1; P = np.zeros((d, d)); T = np.zeros((d, d)); Q = np.zeros((d, d))
    for b in B: P += b@(b.T@b)@b.T
    for b in B: G = b.T@b; T += b@(b.T@P@b)@b.T; Q += b@(G@G@G)@b.T
    top = lambda M: eigh((M+M.T)/2, eigvals_only=True, subset_by_index=[d-1, d-1])[0]; lt = top(T); return n, d, lt < float(F(x['mu'])), top(T-Q)/lt-(1-1/n)
if __name__ == '__main__':
    t0 = time.time(); ok = True; keys = set(get(49)); ns = range(39, 52)
    for n in ns: x = get(n); s = set(x) == keys and x['n'] == n and x['d'] == 1+n*(n-1) and all(isinstance(z, str) and str(F(z)) == z for z in x['g']+x['w']+[x['mu'], x['psi']]) and len(x['g']) == 3 and len(x['w']) == 7; ok &= s; s or print('schema', n, 'FAIL')
    with ProcessPoolExecutor(14) as ex:
        a = [ex.submit(exact, n) for n in reversed(ns)]; c = [ex.submit(control, k) for k in ('mu low', 'mu high')]; b = [ex.submit(dense, n) for n in reversed(ns)]
        for f in a: n, r, t = f.result(); ok &= r is True; print('exact n', n, r, '%.0fs' % t, flush=True)
        for f in c: k, r = f.result(); ok &= r; print('control', k, 'rejected', r, flush=True)
        for f in b: n, d, m, e = f.result(); ok &= bool(m) and e > 5e-8; print('dense n %d d %d lam_max(T) < mu: %s  excess %.4e' % (n, d, m, e), flush=True)
    print('ALL PASS' if ok else 'FAILED', '%.0fs' % (time.time()-t0)); sys.exit(0 if ok else 1)
