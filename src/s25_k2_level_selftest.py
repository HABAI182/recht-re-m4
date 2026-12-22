"""Test of the reduction used in s25_k2_cert38_referee.py: random invariant kernels, N = 6, on (a) all words of length <= 3, (b) the same with a marked letter,
(c) the words of types 012, 0012, 0102 (three types with three letters, so that the convention for S_3 is visible).
The generalised eigenvalues of (level matrix, level Gram matrix) must be exactly the distinct eigenvalues of the dense kernel; in (c) the inverse convention must fail."""
import os; os.environ['OPENBLAS_NUM_THREADS'] = '1'
import sys, random, numpy as np
from fractions import Fraction as F
from itertools import product, permutations
import s25_k2_cert38_referee as R
from scipy.linalg import eigh
def run(marked, seed, only=None):
    rnd = random.Random(seed); N = 6; deg = 3; tab = {}; al = list(range(N))+(['k'] if marked else [])
    types = [w for L in range(deg+1) for w in R.growth(L, marked)]; words = [w for L in range(deg+1) for w in product(al, repeat=L)]
    if only: types = only; words = [tuple(x[i] for i in p) for p in types for x in permutations(range(N), 3)]
    def val(u, v):
        j = R.rel(u+v); a = (j[:len(u)], j[len(u):]); j = R.rel(v+u); b = (j[:len(v)], j[len(v):])
        if a not in tab: tab[a] = tab[b] = F(rnd.randint(-99, 99))
        return tab[a]
    M = np.array([[float(val(u, v)) for v in words] for u in words]); spec = np.linalg.eigvalsh(M); got = []; wrong = 0
    for r in range(deg+1):
        H = np.array(R.level(tab, types, N, r)[1], float); G = np.array(R.level({k: F(int(k[0] == k[1])) for k in tab}, types, N, r)[1], float); e = eigh(H, G, eigvals_only=True); got += list(e)
        if r == 3:
            # partial transpose = inverse convention
            H2 = H.copy(); m = len(H)//6
            for i in range(m):
                for j in range(m): H2[6*i:6*i+6, 6*j:6*j+6] = H[6*i:6*i+6, 6*j:6*j+6].T
            wrong = max(min(abs(spec-x)) for x in eigh(H2, G, eigvals_only=True))
    got = np.array(got); a = max(min(abs(spec-x)) for x in got); b = max(min(abs(got-x)) for x in spec); print('types', len(types), 'marked', marked, 'words', len(words), 'level eigenvalue not in dense: %.1e, dense not in levels: %.1e, inverse convention: %.1e' % (a, b, wrong), flush=True); return a < 1e-7 and b < 1e-7 and (wrong > 1e-3 or not only)
if __name__ == '__main__': ok = run(False, 1) & run(True, 2) & run(False, 3, [(0, 1, 2), (0, 0, 1, 2), (0, 1, 0, 2)]); print('PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
