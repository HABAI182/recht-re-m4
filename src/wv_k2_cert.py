"""k=2, level 3, scaling T<=n^2 (extremal point A_a=I):  n(n-1) - (T-Q) = SOS.  Kernels at the scalar point removed from S0_0 and Ak_0.
usage: wv_k2_cert.py n [bits]   exact rational certificate at fixed n"""
from cert_lib import *
from m6_exact_cert import quotient, round_exact
from wv_k2_sdp import SP, cached
import sys, json
def data(n, spec='L3'):
    blk = []
    for nm, X, B, E in at_n(cached('wv_'+spec, SP[spec]), n):
        if X == '1-T': E = [[{p: c*(n*n if len(p) == len(B[i][0])+len(B[j][0]) else 1) for p, c in E[i][j].items()} for j in range(len(B))] for i in range(len(B))]
        blk.append((nm, X, B, E))
    return blk, {(): n*(n-1), (0, 1, 1, 0): -n*(n-1)}
def reduced(blk, n):
    info = {}
    for nm, sh in (('S0_0', 0), ('Ak_0', 1)):
        b = [x[0] for x in blk].index(nm); v = [Fr(ff(n-sh, len(set(w)-{K}))) for w, _ in blk[b][2]]; blk, I, c = quotient(blk, b, v, 0); info[b] = (v, I, c)
    return blk, info
if __name__ == '__main__':
    n = int(sys.argv[1]); bits = int(sys.argv[2]) if len(sys.argv) > 2 else 40; t0 = time.time(); blk0, tgt = data(n); blk, info = reduced(blk0, n)
    good = False                                    # several equivalent scalings; every candidate is judged only by the exact test
    for tol in (1e-10, 1e-8, 1e-7, 1e-6):
        for nm_, sc in (('const', lambda p: 1.0/n**2), ('mild', lambda p: 1.0/n**(2+max(0, len(set(p))-len(p)/2))), ('half', lambda p: float(n)**(-len(set(p))/2)/n**2), ('orbit', lambda p: 1.0/ff(float(n), len(set(p))))):
            t, G, st, D = center(blk, tgt, n, tol=tol, scale=sc)
            if not t > 1e-9: continue
            H, ok, neq = round_exact(blk, tgt, G, bits); pv = [ldl(h) for h in H]; good = ok and all(p is not None and min(p) > 0 for p in pv)
            if good: break
        if good: break
    print('n', n, 'scaling', nm_, 'tol', tol, 't=%.3e' % t, st, 'PASS (residual zero on %d patterns, all pivots > 0)' % neq if good else 'FAIL', '%.1fs' % (time.time()-t0))
    if good:
        full = []
        for bb, h in enumerate(H):
            if bb in info:
                v, I, c = info[bb]; k = len(v); F = [[Fr(0)]*k for _ in range(k)]; ci = [c[i] for i in I]
                for x, i in enumerate(I):
                    for y, j in enumerate(I): F[i][j] = h[x][y]
                    F[i][0] = F[0][i] = -sum(p*q for p, q in zip(h[x], ci))
                F[0][0] = sum(ci[x]*h[x][y]*ci[y] for x in range(k-1) for y in range(k-1)); h = F
            full.append(h)
        json.dump(dict(k=2, n=n, scaling='T=sum A_b A_a^2 A_b <= n^2', statement='n(n-1) - (T-Q) = averaged SOS', blocks=[dict(name=x[0], X=x[1].replace('1-T', 'n^2-T'), basis=[[list(w), [list(r) for r in S]] for w, S in x[2]], gram=[[str(q) for q in r] for r in h]) for x, h in zip(blk0, full)],
                       kernel={blk0[b][0]: [str(x) for x in v] for b, (v, I, c) in info.items()}), open(r'D:\AutoMath\recht_re4\workspace\wv_k2_cert_n%d.json' % n, 'w'))
