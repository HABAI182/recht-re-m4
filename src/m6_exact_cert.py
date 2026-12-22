"""exact rational certificate for +-W_6 <= I at a fixed n.  usage: m6_exact_cert.py L|U n [bits]
identity: 1 -+ n^6*(abcdef orbit mean) = <G_A0,.> + n-orbit <G_Ak,.>;  the Ak blocks stand for ONE k, the n equal copies are carried by the factor n"""
import sys, json
from cert_lib import *
from m6_orbit_sdp import SPEC, cached
def data(side, n):
    blk = at_n(cached('m6_L7', SPEC['L7']), n); tgt = {(): 1, (0, 1, 2, 3, 4, 5): (1 if side == 'L' else -1)*n**6}
    return blk, tgt
def kernel(blk, n):
    """scalar point A_i=I/n: vector of the trivial Ak block"""
    b = [x[0] for x in blk].index('Ak_0'); B = blk[b][2]; return b, [Fr(ff(n-1, len(set(w)-{K})), n**len(w)) for w, _ in B]
def quotient(blk, b, v, piv):
    """impose G v = 0 on block b by the change of basis e_i -> e_i - (v_i/v_piv) e_piv ... G = C^T H C with C = [I | -v/v_piv]"""
    name, X, B, E = blk[b]; k = len(B); I = [i for i in range(k) if i != piv]; c = {i: Fr(v[i], 1)/v[piv] for i in I}
    # G_ij=H_ij, G_i,piv = -sum_j H_ij c_j, G_piv,piv = sum c H c  -> <G,E> = <H, E'>, E'_ij = E_ij - c_j E_i,piv - c_i E_piv,j + c_i c_j E_piv,piv
    def comb(*ts):
        d = {}
        for q, e in ts:
            for p, x in e.items(): d[p] = d.get(p, 0)+q*x
        return {p: x for p, x in d.items() if x != 0}
    E2 = [[comb((1, E[i][j]), (-c[j], E[i][piv]), (-c[i], E[piv][j]), (c[i]*c[j], E[piv][piv])) for j in I] for i in I]
    out = list(blk); out[b] = (name, X, [B[i] for i in I], E2); return out, I, c
def round_exact(blk, tgt, G, bits, order=None):
    var, ix, eq = system(blk, tgt); ps = list(eq); rows = []; rhs = []
    for p in ps:
        L = 1
        for c in eq[p].values(): L = lcm(L, Fr(c).denominator)
        rows.append({v: int(c*L) for v, c in eq[p].items()}); rhs.append(Fr(tgt.get(p, 0))*L)
    x0 = [Fr(round(G[b][i, j]*2**bits), 2**bits) for b, i, j in var]
    if order is None: order = sorted(range(len(var)), key=lambda v: -abs(G[var[v][0]][var[v][1], var[v][2]])**0+0 if False else (var[v][1] == var[v][2], v))
    x = exact_repair(rows, rhs, x0, order); H = []
    for b, (_, _, B, _) in enumerate(blk): H.append([[x[ix[(b, min(i, j), max(i, j))]] for j in range(len(B))] for i in range(len(B))])
    ok = all(sum(Fr(c)*x[v] for v, c in eq[p].items()) == tgt.get(p, 0) for p in ps)
    return H, ok, len(ps)
if __name__ == '__main__':
    side, n = sys.argv[1], int(sys.argv[2]); bits = int(sys.argv[3]) if len(sys.argv) > 3 else 40; t0 = time.time()
    blk0, tgt = data(side, n); blk = blk0; ker = None
    if side == 'U': b, v = kernel(blk0, n); piv = 0; blk, I, c = quotient(blk0, b, v, piv); ker = (b, v)
    t, G, st, D = center(blk, tgt, n); print(side, n, 'margin t=%.3e' % t, st, '%.1fs' % (time.time()-t0), 'blocks', [len(x[2]) for x in blk], flush=True)
    if t <= 0: sys.exit('no interior')
    mx = max(abs(g).max() for g in G); print('max |G| %.2e' % mx)
    H, ok, neq = round_exact(blk, tgt, G, bits); print('repaired: residual zero on', neq, 'patterns:', ok, '%.1fs' % (time.time()-t0), flush=True)
    dev = max(abs(float(H[b][i][j])-G[b][i, j]) for b in range(len(G)) for i in range(len(G[b])) for j in range(len(G[b]))); print('max deviation from float %.2e' % dev)
    piv_ = [ldl(h) for h in H]; good = ok and all(p is not None and all(x > 0 for x in p) for p in piv_)
    print('LDL^T pivots all > 0:', [None if p is None else '%.1e' % float(min(p)) for p in piv_]); print(side, n, 'PASS' if good else 'FAIL', 'max digits', max(len(str(x)) for h in H for r in h for x in r), '%.1fs' % (time.time()-t0))
    if good:
        full = []
        for bb, h in enumerate(H):
            if side == 'U' and bb == b:
                k = len(blk0[b][2]); F = [[Fr(0)]*k for _ in range(k)]; ci = [c[i] for i in I]
                for a, i in enumerate(I):
                    for q, j in enumerate(I): F[i][j] = h[a][q]
                    F[i][piv] = F[piv][i] = -sum(x*y for x, y in zip(h[a], ci))
                F[piv][piv] = sum(ci[a]*h[a][q]*ci[q] for a in range(k-1) for q in range(k-1)); h = F
            full.append(h)
        json.dump({'m': 6, 'n': n, 'side': side, 'statement': '1 %s W_6 = SOS' % ('+' if side == 'L' else '-'), 'blocks': [{'name': x[0], 'X': x[1], 'basis': [[list(w), [list(r) for r in S]] for w, S in x[2]], 'gram': [[str(q) for q in r] for r in h]} for x, h in zip(blk0, full)],
                   'kernel': None if ker is None else {'block': 'Ak_0', 'vector': [str(x) for x in ker[1]], 'deleted_index': piv}}, open(r'D:\AutoMath\recht_re4\workspace\m6_cert_%s_n%d.json' % (side, n), 'w'))
