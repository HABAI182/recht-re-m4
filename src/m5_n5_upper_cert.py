"""W_{5,5} <= I :  exact rational L5 certificate at n=5 (upper side), scaling sum A_i <= I, W = 5^5 * (orbit mean of A_a A_b A_c A_d A_e).
  usage: m5_n5_upper_cert.py build | verify
build : S_5-reduced SDP, kernel of the uniform point A_i=I/5 factored out, rational rounding, exact repair.
verify: imports nothing from the builder; reads the JSON, expands every square into words over {1..5} and compares coefficients in Fraction."""
import sys, json, time, itertools, os
from fractions import Fraction as Fr
F = r'D:\AutoMath\recht_re4\workspace\m5_n5_upper_cert.json'
def build():
    from cert_lib import center, ldl, ff, K
    from ncsos_lib import cached, at_n, solve_moment
    from m6_exact_cert import quotient, round_exact
    n = 5; b0 = at_n(cached('s16_m5_L5', [('A0', 'A0', 2, False), ('Ak', 'Ak', 2, True)]), n); tgt = {(): 1, (0, 1, 2, 3, 4): -n**5}
    r = solve_moment(b0, n, {(0, 1, 2, 3, 4): n**5}, 1e-10); print('SDP sup(+W_55) = %.9f (dual %.9f) %s' % (r['primal'], r['dual'], r['status']))
    b = [x[0] for x in b0].index('Ak_0'); v = [Fr(ff(n-1, len(set(w)-{K})), n**len(w)) for w, _ in b0[b][2]]; blk, I, c = quotient(b0, b, v, 0)
    t, G, st, D = center(blk, tgt, n); print('margin %.3e' % t, st, 'blocks', [len(x[2]) for x in blk], 'Gram entries', sum(len(x[2])*(len(x[2])+1)//2 for x in b0))
    for bits in (10, 14, 18, 24, 32, 40):
        H, ok, neq = round_exact(blk, tgt, G, bits); pv = [ldl(h) for h in H]
        if ok and all(p is not None and min(p) > 0 for p in pv): break
    else: sys.exit('no certificate')
    print('bits', bits, 'equalities', neq); out = []
    for i, (x, h) in enumerate(zip(b0, H)):
        if i == b:
            k = len(v); g = [[Fr(0)]*k for _ in v]; ci = [c[a] for a in I]
            for p, a in enumerate(I):
                for q, e in enumerate(I): g[a][e] = h[p][q]
                g[a][0] = g[0][a] = -sum(s*y for s, y in zip(h[p], ci))
            g[0][0] = sum(ci[p]*h[p][q]*ci[q] for p in range(k-1) for q in range(k-1)); h = g
        out.append(dict(name=x[0], X=x[1], basis=[[list(w), [list(q) for q in S]] for w, S in x[2]], gram=[[str(y) for y in q] for q in h]))
    json.dump(dict(m=5, n=5, side='upper', statement='1 - W_{5,5} = averaged SOS with multipliers A_0 = 1 - sum A_i and A_k', bits=bits, sdp_sup=r['primal'], kernel=dict(block='Ak_0', vector=[str(y) for y in v]), blocks=out), open(F, 'w'))
def verify():
    t0 = time.time(); J = json.load(open(F)); L = range(1, 6); tot = {}; ok = True; info = {}
    def vec(w, rows, mark):                          # F_p : antisymmetrised over columns, row 1 implicit
        lab = [i for i in L if i != mark]; sh = [len(r) for r in rows]; w1 = sh[0] if sh else 0; cur = lab[w1:]; T = []
        for s in sh: T.append(cur[:s]); cur = cur[s:]
        cols = [[lab[c]]+[r[c] for r in T if len(r) > c] for c in range(w1)]; out = {}
        for ps in itertools.product(*[list(itertools.permutations(c)) for c in cols]):
            g = {}; sg = 1
            for c, p in zip(cols, ps):
                g.update(zip(c, p)); q = [c.index(x) for x in p]; sg *= (-1)**sum(q[a] > q[b] for a in range(len(q)) for b in range(a+1, len(q)))
            for pl in itertools.product(*[list(itertools.permutations(r)) for r in T]):
                m = {s: g[x] for Sr, r in zip(rows, pl) for s, x in zip(Sr, r)}; fr = [x for x in dict.fromkeys(w) if x != 'k' and x not in m]; av = [x for x in lab if x not in m.values()]
                for t in itertools.permutations(av, len(fr)):
                    mm = dict(m); mm.update(zip(fr, t)); mm['k'] = mark; z = tuple(mm[x] for x in w); out[z] = out.get(z, 0)+sg
        nc = 1
        for c in cols: nc *= len(list(itertools.permutations(c)))
        return out, nc
    cls = lambda w: min(tuple(dict((x, i) for i, x in enumerate(dict.fromkeys(z)))[y] for y in z) for z in (w, w[::-1]))
    for B in J['blocks']:
        mark = 1 if B['X'] == 'Ak' else None; V = [vec(tuple(w), [tuple(r) for r in S], mark) for w, S in B['basis']]; G = [[Fr(y) for y in r] for r in B['gram']]; k = len(G); nc = V[0][1]
        ok &= all(G[i][j] == G[j][i] for i in range(k) for j in range(k))
        for i in range(k):
            for j in range(k):
                if not G[i][j]: continue
                for u, a in V[i][0].items():
                    for v, c in V[j][0].items():
                        q = G[i][j]*a*c/nc
                        if mark: z = cls(u[::-1]+(mark,)+v); tot[z] = tot.get(z, 0)+q
                        else:
                            z = cls(u[::-1]+v); tot[z] = tot.get(z, 0)+q
                            for x in L: z = cls(u[::-1]+(x,)+v); tot[z] = tot.get(z, 0)-q
        ker = 0
        if B['name'] == J['kernel']['block']:
            v = [Fr(y) for y in J['kernel']['vector']]; z = all(sum(G[i][j]*v[j] for j in range(k)) == 0 for i in range(k)) and v[0] != 0; ok &= z; ker = 1; G = [r[1:] for r in G[1:]]
        M = [r[:] for r in G]; piv = []               # exact LDL^T
        for p in range(len(M)):
            d = M[p][p]; piv.append(d)
            if d <= 0: ok = False; break
            for i in range(p+1, len(M)):
                f = M[i][p]/d; M[i] = [x-f*y for x, y in zip(M[i], M[p])]
        info[B['name']] = dict(size=k, kernel_dim=ker, min_pivot='%.3e' % float(min(piv)), positive=min(piv) > 0)
    orb = 120                                         # 5^5 * orbit mean of the 120 injective words
    want = {(): Fr(1), (0, 1, 2, 3, 4): Fr(-5**5)}
    # tot sums the coefficients over each S_5 x reversal class, i.e. it is the value on class-mean moments
    res = [z for z in set(tot) | set(want) if tot.get(z, 0) != want.get(z, 0)]; ok &= not res
    # floating sanity check on random PSD tuples with sum <= I (d=3): lambda_max(W) <= 1
    import numpy as np
    rng = np.random.default_rng(0); wmax = 0
    for _ in range(200):
        X = rng.normal(size=(5, 3, 3)); A = np.einsum('iab,icb->iac', X, X)*rng.exponential(size=(5, 1, 1)); A /= np.linalg.eigvalsh(A.sum(0))[-1]; S = sum(A[p[0]]@A[p[1]]@A[p[2]]@A[p[3]]@A[p[4]] for p in itertools.permutations(range(5))); wmax = max(wmax, np.linalg.eigvalsh((S+S.T)/2)[-1]*5**5/120)
    print(json.dumps(dict(PASS=bool(ok), classes=len(set(tot) | set(want)), nonzero_residuals=len(res), blocks=info, random_max_W=round(float(wmax), 4), seconds=round(time.time()-t0, 1)), indent=1)); return ok
if __name__ == '__main__': build() if sys.argv[1] == 'build' else sys.exit(0 if verify() else 1)
