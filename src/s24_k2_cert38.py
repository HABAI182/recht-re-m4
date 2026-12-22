"""k = 2 certificate search with Lemma K cuts.  n(n-1)-(T-Q) = SOS + sum_k h*A_k h + f*(n^2-T)f + g*(c n-P)g + sum_k h*(c' n-(P-A_k^2))h, scaling T <= n^2.
c >= sqrt((sqrt n+1)/2), c' >= sqrt((sqrt(n-1)+1)/2) rational (Lemma K for n and, dropping A_k, for n-1 letters).  Scalar-point kernels are quotiented out.
usage: n spec(3|4 followed by p and/or k) scaling_index [seconds] [bits]     saves float and, if exact test passes, workspace/s24_k2_cert_n{n}.json"""
import sys, json, time, math, pickle
import ncsos_lib as NL
from cert_lib import *
import cert_lib
from m6_exact_cert import quotient, round_exact
from s24_k2_scal import SCAL
_o = NL.middle_terms; NL.middle_terms = lambda X: [(1, ()), (-1, ('m0', 'm0'))] if X == 'c-P' else [(1, ()), (-1, ('m0', 'm0')), (1, (K, K))] if X == 'ck-Pk' else _o(X)
def up(n, dg=8): c = Fr(math.ceil(((n**.5+1)/2)**.5*10**dg), 10**dg); assert 2*c*c >= 1 and (2*c*c-1)**2 >= n; return c
def data(n, spec):
    L = spec[0]; blk = []
    for nm, X, B, E in at_n(cached('wv_L'+L, None), n):
        if X == '1-T': E = [[{p: c*(n*n if len(p) == len(B[i][0])+len(B[j][0]) else 1) for p, c in E[i][j].items()} for j in range(len(B))] for i in range(len(B))]
        blk.append((nm, X, B, E))
    D = 2 if L == '3' else 3
    for ch, nm, one, c in (('p', 's23_P%d', 's23_one%d', up(n)), ('k', 's23_Pk%d', 's23_onek%d', up(n-1))):
        if ch in spec:
            for (a, X, bs, E), (_, _, b2, E1) in zip(at_n(cached(nm % D, None), n), at_n(cached(one % D, None), n)):
                assert bs == b2; k = len(bs); blk.append((a, X, bs, [[{p: v for p in set(E[i][j]) | set(E1[i][j]) if (v := E[i][j].get(p, 0)+(c*n-1)*E1[i][j].get(p, 0))} for j in range(k)] for i in range(k)]))
    return blk, {(): n*(n-1), (0, 1, 1, 0): -n*(n-1)}
def reduce_(blk, n):
    info = {}
    for nm, sh in (('S0_0', 0), ('Ak_0', 1), ('P_0', 0), ('Pk_0', 1)):
        if nm not in [x[0] for x in blk]: continue
        b = [x[0] for x in blk].index(nm); v = [Fr(ff(n-sh, len(set(w)-{K}))) for w, _ in blk[b][2]]; blk, I, cc = quotient(blk, b, v, 0); info[b] = (v, I, cc)
    return blk, info
if __name__ == '__main__':
    n, spec, si = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]); LIM = float(sys.argv[4]) if len(sys.argv) > 4 else 50; bits = int(sys.argv[5]) if len(sys.argv) > 5 else 50; t0 = time.time()
    blk0, tgt = data(n, spec); blk, info = reduce_(blk0, n); print(n, spec, 'setup %.0fs' % (time.time()-t0), 'eqs', len(system(blk, tgt)[2]), flush=True); best = None; good = False
    for nm, sc in SCAL(si):
        for tol, tmax in ((1e-9, None), (1e-7, 1e-4)):
            if time.time()-t0 > LIM: break
            t, G, st, D = center(blk, tgt, n, tol=tol, scale=sc, tmax=tmax); print(n, spec, nm, 't=%.3e' % t, st, '%.0fs' % (time.time()-t0), flush=True)
            if t > 0 and (best is None or t > best[0]): best = (t, G); pickle.dump((n, spec, nm, t, G), open(r'D:\AutoMath\recht_re4\workspace\scratch\s24\float_%d_%s_%d.pkl' % (n, spec, si), 'wb'))
            if t > 1e-11 and all(np.isfinite(g).all() for g in G):
                H, ok, neq = round_exact(blk, tgt, G, bits); pv = [ldl(h) for h in H]; good = ok and all(p is not None and min(p) > 0 for p in pv)
                print(n, spec, nm, 'exact identity', ok, neq, 'PSD', good, [x[0] for x, p in zip(blk, pv) if p is None or min(p) <= 0], '%.0fs' % (time.time()-t0), flush=True)
            if good: break
        if good: break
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
        json.dump(dict(k=2, n=n, spec=spec, c=str(up(n)), ck=str(up(n-1)), scaling='T <= n^2, P <= c n, P-A_k^2 <= ck n (sharp Lemma K)', statement='n(n-1) - (T-Q) = averaged SOS',
            blocks=[dict(name=x[0], X={'1-T': 'n^2-T', 'c-P': 'cn-P', 'ck-Pk': 'ckn-P+Ak^2'}.get(x[1], x[1]), basis=[[list(w), [list(r) for r in S]] for w, S in x[2]], gram=[[str(q) for q in r] for r in h]) for x, h in zip(blk0, full)],
            kernel={blk0[b][0]: [str(x) for x in v] for b, (v, I, cc) in info.items()}), open(r'D:\AutoMath\recht_re4\workspace\s24_k2_cert_n%d_%s_%d.json' % (n, spec, si), 'w')); print(n, spec, 'CERTIFICATE WRITTEN', flush=True)
