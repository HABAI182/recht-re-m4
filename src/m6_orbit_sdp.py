"""S_n-reduced L6/L7 NC-SOS SDP for Recht-Re m=6. Normalisation sum A_i <= I, W = n^6 m(abcdef)  (=W of the sum<=nI scaling).
usage: m6_orbit_sdp.py scalar|desa N|random N|full N L6|L7|known|solve LEVEL n sign"""
import sys, json, time
from ncsos_lib import *
import numpy as np
SPEC = {'L6': [('B', '1', 3, False), ('A0', 'A0', 2, False), ('Ak', 'Ak', 2, True)], 'L7': [('A0', 'A0', 3, False), ('Ak', 'Ak', 3, True)]}
W = r'D:\AutoMath\recht_re4\workspace\\'
def blocks(level, n): return at_n(cached('m6_'+level, SPEC[level]), n)
def allpats(L, n):
    out = {()}
    def rec(w, k):
        if w: out.add(canon(w))
        if len(w) < L:
            for c in range(min(k+1, n)): rec(w+(c,), max(k, c+1))
    rec((), 0); return out
def blockmats(blk, mom, n):
    r = []
    for name, X, B, E in blk:
        M = np.array([[float(sum(c*mom[p] for p, c in d.items())) for d in R] for R in E])
        D = np.array([max([abs(float(c))/ff(float(n), len(set(p))) for p, c in E[i][i].items()])**-.5 for i in range(len(B))]); r.append((name, M*D[:, None]*D[None, :]))
    return r
def sup(level, n, m, sign, tol=1e-9, **kw):
    return solve_moment(blocks(level, n), n, {tuple(range(m)): sign*n**m}, tol, **kw)
def desa_moments(n, L):
    """A_j = (I + u z_j^T + z_j u^T)/n in the rational coordinates (u; c e_i), c^2=n/(n-1); state u"""
    c2 = Fr(n, n-1); f = [[Fr(int(i == j))-Fr(1, n) for i in range(n)] for j in range(n)]
    def app(j, v): return [v[0]+c2*sum(a*b for a, b in zip(f[j], v[1:]))]+[a+v[0]*b for a, b in zip(v[1:], f[j])]
    mom = {}
    for p in allpats(L, n):
        v = [Fr(1)]+[Fr(0)]*n
        for x in reversed(p): v = app(x, v)
        mom[p] = v[0]/n**len(p)
    return mom
if __name__ == '__main__':
    a = sys.argv; t0 = time.time()
    if a[1] == 'scalar':
        for lv in SPEC:
            for n in (6, 8, 100):
                bad = []
                for name, X, B, E in blocks(lv, n):
                    M = [[sum(Fr(c, n**len(p)) for p, c in d.items()) for d in R] for R in E]; z = all(x == 0 for R in M for x in R)
                    if name in ('B_0', 'Ak_0'): z = (not z) and all(M[i][j]*M[0][0] == M[i][0]*M[0][j] for i in range(len(B)) for j in range(len(B)))   # rank one
                    if not z: bad.append(name)
                print(lv, n, 'scalar point: nontrivial & A0 blocks zero, trivial blocks rank 1:', 'OK' if not bad else bad, flush=True)
    elif a[1] == 'desa':
        n = int(a[2]); mom = desa_moments(n, 7); val = n**6*mom[tuple(range(6))]; print('De Sa n', n, 'exact -W =', -val, float(-val))
        for lv in SPEC:
            print(lv, 'min eig over blocks %.2e' % min(np.linalg.eigvalsh(M)[0] for _, M in blockmats(blocks(lv, n), mom, n)))
    elif a[1] == 'random':
        n = int(a[2]); rng = np.random.default_rng(int(a[3])); d = 3; L = rng.normal(size=(n, d, d)); A = np.einsum('iab,icb->iac', L, L); A /= np.linalg.eigvalsh(A.sum(0))[-1]*1.1
        from itertools import permutations as P
        S = np.zeros((d, d)); dp = {frozenset(): np.eye(d)}
        for _ in range(6):
            nd = {}
            for s, v in dp.items():
                for i in range(n):
                    if i not in s: t = s | {i}; nd[t] = nd.get(t, 0)+v@A[i]
            dp = nd
        S = sum(dp.values()); w, V = np.linalg.eigh((S+S.T)/2); psi = V[:, 0]; tot = {(): 1.0}; cnt = {(): 1}; vec = psi[None, :]; ws = [()]
        for l in range(7):
            vec = np.einsum('iab,wb->iwa', A, vec).reshape(-1, d); ws = [(i,)+x for i in range(n) for x in ws]; q = vec@psi
            for x, y in zip(ws, q): p = canon(x); tot[p] = tot.get(p, 0)+y; cnt[p] = cnt.get(p, 0)+1
        mom = {p: tot[p]/cnt[p] for p in tot}; print('n', n, 'objective (n)_6 m(abcdef) = %.12e  lambda_min(S6) = %.12e' % (ff(n, 6)*mom[tuple(range(6))], w[0]))
        for lv in SPEC: print(lv, 'min eig %.2e' % min(np.linalg.eigvalsh(M)[0] for _, M in blockmats(blocks(lv, n), mom, n)))
    elif a[1] == 'full':          # reduced optimiser is feasible for the unreduced SDP
        n = int(a[2]); lv = a[3]; r = sup(lv, n, 6, -1); mom = r['mom']; print('reduced value', r['primal'], r['status'])
        for tag, X, D, mk in SPEC[lv]:
            ws = [w for l in range(D+1) for w in product(range(n), repeat=l)]; M = np.zeros((len(ws),)*2)
            mid = {'1': [(1, ())], 'A0': [(1, ())]+[(-1, (i,)) for i in range(n)], 'Ak': [(1, (0,))]}[X]; memo = {}
            for i, u in enumerate(ws):
                for j in range(i, len(ws)): M[i, j] = M[j, i] = sum(c*mom[canon(u[::-1]+m+ws[j])] for c, m in mid)
            print(' full', X, M.shape, 'min eig %.2e' % np.linalg.eigvalsh(M)[0], flush=True)
    elif a[1] == 'known':
        for lv in SPEC:
            for m, n in ((4, 4), (4, 5), (4, 8), (5, 5), (5, 6), (5, 7), (5, 8), (5, 100)):
                c = ff(n, m)/n**m; r = [sup(lv, n, m, s)['primal'] for s in (1, -1)]
                print(lv, 'm', m, 'n', n, 'sup R_+ %.7f  sup R_- %.7f' % (r[0], r[1]), flush=True)
    elif a[1] == 'solve':
        lv, n, s = a[2], int(a[3]), int(a[4]); r = sup(lv, n, 6, s)
        out = {k: r[k] for k in ('primal', 'dual', 'status', 'time', 'iters', 'comp', 'rp', 'rd')}; out.update(level=lv, n=n, side='upper' if s > 0 else 'lower')
        print(json.dumps(out), flush=True)
    print('# %.1fs' % (time.time()-t0))
