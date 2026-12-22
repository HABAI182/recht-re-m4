"""k=2, 29<=n<=38: Level 3 + sharp Lemma K cut.  Scaling T <= n^2.  Lemma K' : lam_max(P)^2 <= ((sqrt n+1)/2) lam_max(T), hence P <= c n I for every rational c with (2c^2-1)^2 >= n, 2c^2>=1.
exact rational certificate  n(n-1) - (T-Q) = SOS + sum_k h* A_k h + f*(n^2-T)f + g*(c n - P)g.   usage: n"""
import sys, json, time, math
import ncsos_lib as NL
from cert_lib import *
from m6_exact_cert import quotient, round_exact
import wv_k2_cert as WC
_o = NL.middle_terms; NL.middle_terms = lambda X: [(1, ()), (-1, ('m0', 'm0'))] if X == 'c-P' else _o(X)
def data(n, c):
    blk, tgt = WC.data(n); PP = at_n(cached('s16_cP2', [('P', 'c-P', 2, False)]), n); one = at_n(cached('s16_one2', [('one', '1', 2, False)]), n)
    for (a, X, bs, E), (_, _, b2, E1) in zip(PP, one):
        assert bs == b2; k = len(bs); blk.append((a, X, bs, [[{p: v for p in set(E[i][j]) | set(E1[i][j]) if (v := E[i][j].get(p, 0)+(c*n-1)*E1[i][j].get(p, 0))} for j in range(k)] for i in range(k)]))
    return blk, tgt
if __name__ == '__main__':
    n = int(sys.argv[1]); t0 = time.time(); LIM = 45; good = False; log = []; c0 = ((n**.5+1)/2)**.5; SC = {'const': lambda p: 1.0/n**2}
    for e in (.25, .5, .75, 1.0): SC['mild%g' % e] = lambda p, e=e: 1.0/n**(2+max(0, e*(len(set(p))-len(p)/2)))
    for e in (.25, .5, .75): SC['let%g' % e] = lambda p, e=e: float(n)**(-e*len(set(p)))/n**2
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else None
    if seed is not None:                              # randomised solver scalings; acceptance is decided only by the exact test
        rng = np.random.default_rng(seed); SC = {}
        for i in range(400): z = rng.uniform(-.3, 1.1), rng.uniform(-.2, .5), rng.uniform(0, 2.2); SC['r%d' % i] = lambda p, z=z: float(n)**(-z[0]*len(set(p))+z[1]*len(p)/2-z[2])
    SC['nosq'] = lambda p: 1.0/n; SC['one'] = lambda p: 1.0
    for dg in ((4, 5, 7) if seed is None else ((2, 3, 4)[seed % 3],)):
        c = Fr(math.ceil(c0*10**dg), 10**dg); assert 2*c*c >= 1 and (2*c*c-1)**2 >= n; blk0, tgt = data(n, c); blk = blk0; info = {}
        for nm, sh in (('S0_0', 0), ('Ak_0', 1), ('P_0', 0)):       # all three forms vanish at the extremal point A_a = I (c>1)
            b = [x[0] for x in blk].index(nm); v = [Fr(ff(n-sh, len(set(w)-{K}))) for w, _ in blk[b][2]]; blk, I, cc = quotient(blk, b, v, 0); info[b] = (v, I, cc)
        for tmax in (None, 1e-3, 1e-5):
            for tol in (1e-10, 1e-8, 1e-7):
                for nm_, sc in SC.items():
                    if time.time()-t0 > LIM: break
                    t, G, st, D = center(blk, tgt, n, tol=tol, scale=sc, tmax=tmax); log.append((float('%.1e' % t), nm_, dg))
                    if not t > 1e-10 or not all(np.isfinite(g).all() for g in G): continue
                    for bits in (40, 60):
                        H, ok, neq = round_exact(blk, tgt, G, bits); pv = [ldl(h) for h in H]; good = ok and all(p is not None and min(p) > 0 for p in pv)
                        if good: break
                    if good: break
                if good: break
            if good: break
        if good: break
    print('n', n, 'c', c, nm_, tol, tmax, 'runs', len(log), 'best margins', sorted(log)[-3:], 'PASS (%d classes)' % neq if good else 'FAIL', '%.0fs' % (time.time()-t0), flush=True)
    if good:
        full = []
        for bb, h in enumerate(H):
            if bb in info:
                v, I, cc = info[bb]; k = len(v); F = [[Fr(0)]*k for _ in range(k)]; ci = [cc[i] for i in I]
                for x, i in enumerate(I):
                    for y, j in enumerate(I): F[i][j] = h[x][y]
                    F[i][0] = F[0][i] = -sum(p*q for p, q in zip(h[x], ci))
                F[0][0] = sum(ci[x]*h[x][y]*ci[y] for x in range(k-1) for y in range(k-1)); h = F
            full.append(h)
        json.dump(dict(k=2, n=n, c=str(c), scaling='T <= n^2, P <= c n (sharp Lemma K)', statement='n(n-1) - (T-Q) = averaged SOS', blocks=[dict(name=x[0], X={'1-T': 'n^2-T', 'c-P': 'cn-P'}.get(x[1], x[1]), basis=[[list(w), [list(r) for r in S]] for w, S in x[2]], gram=[[str(q) for q in r] for r in h]) for x, h in zip(blk0, full)], kernel={blk0[b][0]: [str(x) for x in v] for b, (v, I, cc) in info.items()}), open(r'D:\AutoMath\recht_re4\workspace\s16_k2_cutcert_n%d.json' % n, 'w'))
