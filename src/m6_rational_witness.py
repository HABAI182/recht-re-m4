"""Pure-Q witnesses that the m=6 lower inequality fails at n=6,7: A_j = I + q(1 f^T + f 1^T), f=e_j-1/n, q rational, (n-1)q^2<=1, n x n matrices.
Checks with Fractions, no symmetry used: A_j PSD, sum A_j = n I, 1^T W 1 / n < -1.  usage: n q [out.json]"""
import sys, json
from fractions import Fraction as Fr
n, q = int(sys.argv[1]), Fr(sys.argv[2]); I = range(n)
A = [[[Fr(int(a == b))+q*(Fr(int(a == j))+Fr(int(b == j))-Fr(2, n)) for b in I] for a in I] for j in I]
def psd(M):
    M = [r[:] for r in M]
    for p in I:
        if M[p][p] < 0 or (M[p][p] == 0 and any(M[p][s] for s in range(p, n))): return False
        if M[p][p]:
            for i in range(p+1, n):
                c = M[i][p]/M[p][p]; M[i] = [x-c*y for x, y in zip(M[i], M[p])]
    return True
ok = all(psd(M) for M in A) and all(sum(A[j][a][b] for j in I) == (n if a == b else 0) for a in I for b in I)
dp = {0: [Fr(1)]*n}
for _ in range(6):
    nd = {}
    for s, v in dp.items():
        for j in I:
            if not s >> j & 1: w = [sum(x*y for x, y in zip(r, v)) for r in A[j]]; o = nd.get(s | 1 << j); nd[s | 1 << j] = w if o is None else [x+y for x, y in zip(o, w)]
    dp = nd
den = 1
for j in range(6): den *= n-j
v = [sum(x[a] for x in dp.values())/den for a in I]; r = sum(v)/n; print('n', n, 'q', q, 'PSD & sum=nI:', ok, ' 1^T W 1/n =', r, '= %.6f' % float(r), ' W*1 parallel to 1:', len(set(v)) == 1, ' EXACT VIOLATION of W>=-I:', ok and r < -1)
if ok and r < -1 and len(sys.argv) > 3: json.dump(dict(m=6, n=n, q=str(q), matrices=[[[str(x) for x in r_] for r_ in M] for M in A], test_vector=[1]*n, quotient=str(r)), open(sys.argv[3], 'w'))
sys.exit(0 if ok and r < -1 else 1)
