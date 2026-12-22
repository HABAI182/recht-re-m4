"""End-to-end numerical test of a uniform m=7 certificate on random complex PSD tuples (no code shared with the generator or the verifier):
  I +- n^7/(n)_7 S_7(A)  ==  sum_{i=0}^n sum_{u,v} K_i(u,v) u* A_i v ,  A_0 = I - sum A_i,   with S_7 summed over all distinct 7-tuples by subset recursion.
usage: m7_identity_test.py cert.json n d seed [tight]"""
import os, sys, json
os.environ['OPENBLAS_NUM_THREADS'] = '2'
import numpy as np
from itertools import product, combinations
C = json.load(open(sys.argv[1])); n, d, seed = map(int, sys.argv[2:5]); rng = np.random.default_rng(seed); eps = 1 if C['side'] == 'L' else -1
L = rng.normal(size=(n, d, d))+1j*rng.normal(size=(n, d, d)); A = np.einsum('iab,icb->iac', L, L.conj())
A /= np.linalg.eigvalsh(A.sum(0))[-1]*(1 if len(sys.argv) > 5 else 1.3); A0 = np.eye(d)-A.sum(0)
S = {0: np.eye(d, dtype=complex)}
for r in range(1, 8): S = {m: sum(A[i]@S[m ^ (1 << i)] for i in c) for c in combinations(range(n), r) for m in [sum(1 << i for i in c)]}
f = 1.0
for j in range(7): f *= n/(n-j)
W = f*sum(S.values()); lhs = np.eye(d)+eps*W
def norm(u, v, k):
    m = {}; return tuple(tuple('k' if x == k else m.setdefault(x, len(m)) for x in w) for w in (u, v))
q = 1.0
for j, e in enumerate(C['e']): q *= (1-j/n)**e
T = {}
for r in C['kernel']:
    val = sum(float(__import__('fractions').Fraction(a))*n**-i for i, a in enumerate(r['num']))/q
    for a, b in ((r['u'], r['v']), (r['v'], r['u'])):
        m = {}; T[(r['X'],)+tuple(tuple('k' if x == 'k' else m.setdefault(x, len(m)) for x in w) for w in (a, b))] = val
words = [w for l in range(4) for w in product(range(n), repeat=l)]; P = np.empty((len(words), d, d), complex)
for i, w in enumerate(words):
    M = np.eye(d, dtype=complex)
    for x in w: M = M@A[x]
    P[i] = M
def term(X, k, Ax):
    K = np.empty((len(words),)*2)
    for i, u in enumerate(words):
        for j in range(i, len(words)): K[i, j] = K[j, i] = T[(X,)+norm(u, words[j], k)]
    return np.einsum('iba,bc,icd->ad', P.conj(), Ax, np.einsum('ij,jab->iab', K, P))
Kt = [term('A0', None, A0)]+[None]*n
K1 = term('Ak', 0, A[0]); Kt[1] = K1
for k in range(1, n):       # relabel 0 <-> k instead of rebuilding the kernel
    p = list(range(n)); p[0], p[k] = k, 0; idx = {w: i for i, w in enumerate(words)} if k == 1 else idx; pi = [idx[tuple(p[x] for x in w)] for w in words]
    if k == 1:
        KK = np.empty((len(words),)*2)
        for i, u in enumerate(words):
            for j in range(i, len(words)): KK[i, j] = KK[j, i] = T[('Ak',)+norm(u, words[j], 0)]
    Q = P[pi]; Kt[k+1] = np.einsum('iba,bc,icd->ad', Q.conj(), A[k], np.einsum('ij,jab->iab', KK, Q))
err = abs(sum(Kt)-lhs).max(); mn = min(np.linalg.eigvalsh((x+x.conj().T)/2)[0] for x in Kt); ok = err < 1e-7 and mn > -1e-8
print(C['side'], 'n', n, 'd', d, 'identity error %.1e' % err, 'min eig of the %d SOS terms %.1e' % (n+1, mn), 'eig W', np.round(np.linalg.eigvalsh((W+W.conj().T)/2)[[0, -1]], 5), 'OK' if ok else 'FAIL'); sys.exit(not ok)
