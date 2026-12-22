"""validates the orbit formulas against brute-force expansion with a random invariant functional (exact integers)"""
import random, sys, time
from ncsos_lib import *
def test(X, D, marked, n, npairs=10**9):
    N = n-1 if marked else n; rng = random.Random(5); val = {}; tot = bad = 0; dim = 0
    L = lambda w: val.setdefault(canon(w), rng.randrange(-10**6, 10**6)); let = list(range(1, N+1))+([K] if marked else [])
    mids = []
    for c, mw in middle_terms(X):
        f = [x for x in dict.fromkeys(mw) if x != K]
        for t in product(let, repeat=len(f)): mm = dict(zip(f, t)); mids.append((c, tuple(K if x == K else mm[x] for x in mw)))
    fdim = {(): 1, (1,): N-1, (2,): N*(N-3)//2, (1, 1): (N-1)*(N-2)//2, (3,): N*(N-1)*(N-5)//6, (2, 1): N*(N-2)*(N-4)//3, (1, 1, 1): (N-1)*(N-2)*(N-3)//6}
    for mu in SHAPES:
        if sum(mu) > D or not exists(mu, N): continue
        B, M = block(X, D, marked, mu); I = independent(B, mu, N); dim += len(I)*fdim[mu]
        g = len(list(colgroup(tableau(mu)[1]))); V = [explicit(p, mu, N) for p in B]
        pr = [(i, j) for i in range(len(B)) for j in range(i, len(B))]; rng.shuffle(pr)
        for i, j in pr[:npairs]:
            s = sum(a*b*c*L(tuple(reversed(u))+m+v) for u, a in V[i].items() for v, b in V[j].items() for c, m in mids)
            t = g*sum(pev(c, n)*L(p) for p, c in M[i][j].items() if len(set(p)) <= n); tot += 1; bad += s != t
        print('  ', X, 'mu', mu, 'size', len(B), 'indep at this n', len(I), flush=True)
    nw = sum(len(let)**l for l in range(D+1)); print(X, 'D', D, 'n', n, 'entries', tot, 'bad', bad, 'dim', dim, 'words', nw, 'OK' if bad == 0 and dim == nw else 'FAIL', flush=True)
if __name__ == '__main__':
    t = time.time(); a = sys.argv; test(a[1], int(a[2]), a[1] == 'Ak', int(a[3]), int(a[4])); print('%.1fs' % (time.time()-t))
