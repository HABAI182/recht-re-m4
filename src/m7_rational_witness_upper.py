"""Rational witnesses for the upper side at m=7, n=7 and 8, by rounding a point found by m7_smooth_probe.py: A_i = B_i B_i' with B_i integer (common scale dropped).
usage: m7_rational_witness_upper.py round probe.npy n d r DEN out.json | check file.json      (check: integers only, from the matrices in the file)"""
import os, sys, json
os.environ['OPENBLAS_NUM_THREADS'] = '1'
import numpy as np
from fractions import Fraction as Fr
from itertools import combinations
m = 7
if sys.argv[1] == 'round':
    n, d, r, D = map(int, sys.argv[3:7]); L = np.load(sys.argv[2]).reshape(n+1, d, r); C = np.linalg.cholesky(np.einsum('iab,icb->ac', L, L)+1e-13*np.eye(d)); B = np.linalg.solve(C, L)[1:]
    B = [[[int(round(float(x)*D)) for x in R] for R in M] for M in B]; A = [[[sum(s*t for s, t in zip(R, S)) for S in M] for R in M] for M in B]
    top = np.linalg.eigvalsh(np.array([[float(sum(M[i][j] for M in A)) for j in range(d)] for i in range(d)]))[-1]
    json.dump(dict(m=m, n=n, dim=d, side='upper', field='Q', integer_matrices=A, sum_bound=int(np.ceil(top*(1+1e-9))), test_vector=[1]+[0]*(d-1)), open(sys.argv[7], 'w')); sys.argv = [sys.argv[0], 'check', sys.argv[7]]
C = json.load(open(sys.argv[2])); n, d, mu = C['n'], C['dim'], C['sum_bound']; A = [np.array(M, dtype=object) for M in C['integer_matrices']]; x = np.array(C['test_vector'], dtype=object); I = np.array([[int(i == j) for j in range(d)] for i in range(d)], dtype=object)
def psd(M):
    M = [[Fr(v) for v in r] for r in M]
    for p in range(d):
        if M[p][p] < 0 or (M[p][p] == 0 and any(M[p][p:])): return False
        if M[p][p]:
            for i in range(p+1, d): q = M[i][p]/M[p][p]; M[i] = [s-q*t for s, t in zip(M[i], M[p])]
    return True
assert not psd(-I)
lev = {0: x}
for k in range(1, m+1): lev = {s: sum(A[i].dot(lev[s ^ (1 << i)]) for i in c) for c in combinations(range(n), k) for s in [sum(1 << i for i in c)]}
N = 1
for j in range(m): N *= n-j
ok = len(A) == n and all((M == M.T).all() and psd(M) for M in A) and psd(mu*I-sum(A)); r = Fr(int(x.dot(sum(lev.values()))), N*int(x.dot(x)))*Fr(n, mu)**m
print('n', n, 'd', d, 'PSD and sum bound certified', ok, 'upper ratio >= %.8f' % float(r), 'EXACT VIOLATION:', ok and r > 1); sys.exit(not (ok and r > 1))
