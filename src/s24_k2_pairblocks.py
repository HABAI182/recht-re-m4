"""Block tables on PAIR patterns: E[i][j] = {(u,v) joint pattern: polynomial in n}, <F_i, K F_j> = sum c K(u,v) for an S_n-invariant kernel K on words.
Same features F_i as ncsos_lib (X = 1), but the two words are kept apart.  usage: D marked(0/1) shape_index"""
import sys, pickle, time
from ncsos_lib import *
DIR = r'D:\AutoMath\recht_re4\workspace\scratch\s24'
def jpat(u, v):
    d = {}; f = lambda x: x if x == K else d.setdefault(x, len(d)); a = tuple(f(x) for x in u); return a, tuple(f(x) for x in v)
def key(u, v): return min(jpat(u, v), jpat(v, u), key=repr)
def acc(d, lw, lm, rw, rm, marked, coef):
    """sum over free slots; labels in lm, rm fixed and distinct inside each word"""
    lf = [s for s in dict.fromkeys(lw) if s != K and s not in lm]; rf = [s for s in dict.fromkeys(rw) if s != K and s not in rm]; C = sorted(set(lm.values()) | set(rm.values())); base = int(marked)+len(C)
    todo = [(0, s) for s in lf]+[(1, s) for s in rf]; A = [dict(lm), dict(rm)]
    def rec(i, fresh):
        if i == len(todo):
            q = key([x if x == K else A[0][x] for x in lw], [x if x == K else A[1][x] for x in rw]); d[q] = padd(d.get(q, ()), pscale(pff(base, fresh), coef)); return
        side, s = todo[i]; used = set(A[side].values())
        for o in C+['f%d' % j for j in range(fresh)]:
            if o not in used: A[side][s] = o; rec(i+1, fresh)
        A[side][s] = 'f%d' % fresh; rec(i+1, fresh+1); del A[side][s]
    rec(0, 0)
def pblock(D, marked, mu):
    B = basis(D, marked, mu); rows, cols = tableau(mu); T = rows[1:]; G = list(colgroup(cols)); M = {}
    for i, p in enumerate(B):
        for j, q in enumerate(B):
            if j < i: continue
            d = {}
            for lm in placements(p, T):
                for s, g in G:
                    for rm in placements(q, [[g[x] for x in r] for r in T]): acc(d, p[0], lm, q[0], rm, marked, s)
            M[i, j] = {k: v for k, v in d.items() if v}
    return B, M
if __name__ == '__main__':
    D, mk, si = map(int, sys.argv[1:4]); t = time.time(); mu = SHAPES[si]; B, M = pblock(D, bool(mk), mu); pickle.dump((mu, B, M), open(DIR+r'\pb_%d_%d_%d.pkl' % (D, mk, si), 'wb')); print(D, mk, mu, len(B), '%.0fs' % (time.time()-t))
