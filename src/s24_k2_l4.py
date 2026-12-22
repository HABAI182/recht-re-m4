"""Level 4 at n = 38, moment-side margin problem (better conditioned than cert_lib.center).  usage: prep n spec | run n spec scaling_index seconds
max t : G_b >= t Diag(D^-2), <G,E[p]> = tgt[p]   is solved through its dual  min tgt.m : M_b(m) >= 0, sum tr(D^-2 M_b) = 1; G_b = z_b + t D^-2."""
import os, sys, pickle, time
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1'); sys.path.insert(0, r'D:\AutoMath\recht_re4\workspace\pylibs')
import numpy as np, clarabel
from scipy import sparse
DIR = r'D:\AutoMath\recht_re4\workspace\scratch\s24'
def prep(n, spec):
    from s24_k2_cert38 import data, reduce_
    from cert_lib import system
    blk0, tgt = data(n, spec); blk, info = reduce_(blk0, n); out = []; pats = sorted({p for _, _, _, E in blk for R in E for d in R for p in d} | set(tgt), key=lambda p: (len(p), p)); ix = {p: i for i, p in enumerate(pats)}
    for nm, X, B, E in blk:
        I, J, Pp, V = [], [], [], []
        for j in range(len(B)):
            for i in range(j+1):
                for p, c in E[i][j].items(): I.append(i); J.append(j); Pp.append(ix[p]); V.append(float(c))
        out.append((nm, len(B), np.array(I), np.array(J), np.array(Pp), np.array(V)))
    pickle.dump((pats, out, {ix[p]: float(c) for p, c in tgt.items()}), open(DIR+r'\num_%d_%s.pkl' % (n, spec), 'wb')); pickle.dump((blk0, blk, tgt, info), open(DIR+r'\exact_%d_%s.pkl' % (n, spec), 'wb'))
def solve(n, pats, blocks, tgt, sc, tol, tl, drop=()):
    N = len(pats); s = np.array([sc(p) for p in pats]); rows, cols, vals = [], [], []; r = 1; cones = [clarabel.ZeroConeT(1)]; Ds = []; tr = np.zeros(N)
    for nm, k, I, J, P, V in blocks:
        d = np.full(k, 1e-300); dg = I == J; np.maximum.at(d, I[dg], np.abs(V[dg]*s[P[dg]])); D = d**-.5; Ds.append(D); v = V*s[P]*D[I]*D[J]
        np.add.at(tr, P[dg], v[dg]); rows.append(r+J*(J+1)//2+I); cols.append(P); vals.append(-v*np.where(dg, 1., 2**.5)); r += k*(k+1)//2; cones.append(clarabel.PSDTriangleConeT(k))
    cs = np.zeros(N); np.maximum.at(cs, np.concatenate(cols), np.abs(np.concatenate(vals))); cs = 1/np.maximum(cs, 1e-300)       # column scaling of the moments
    A = sparse.csc_matrix((np.concatenate([tr*cs]+[v*cs[c] for v, c in zip(vals, cols)]), (np.concatenate([np.zeros(N, int)]+rows), np.concatenate([np.arange(N)]+cols))), shape=(r, N)); b = np.zeros(r); b[0] = 1.
    q = np.zeros(N)
    for i, c in tgt.items(): q[i] = c*s[i]*cs[i]
    f = np.abs(q).max(); st = clarabel.DefaultSettings(); st.verbose = False; st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol; st.max_iter = 300; st.time_limit = float(tl); st.max_threads = 1
    o = clarabel.DefaultSolver(sparse.csc_matrix((N, N)), q/f, A, b, cones, st).solve(); z = np.array(o.z)*f; t = -z[0]; r = 1; G = []
    for (nm, k, *_), D in zip(blocks, Ds):
        g = np.zeros((k, k)); jj, ii = np.tril_indices(k); zz = z[r:r+k*(k+1)//2]; g[ii, jj] = np.where(ii == jj, zz, zz/2**.5); g = np.triu(g)+np.triu(g, 1).T; g = (g+t*np.eye(k))*D[:, None]*D[None]; G.append(g); r += k*(k+1)//2
    return t, G, str(o.status), o.obj_val*f, np.array(o.x)*cs*s
if __name__ == '__main__':
    n, spec = int(sys.argv[2]), sys.argv[3]; t0 = time.time()
    if sys.argv[1] == 'prep': prep(n, spec); print('prep', n, spec, '%.0fs' % (time.time()-t0)); sys.exit()
    pats, blocks, tgt = pickle.load(open(DIR+r'\num_%d_%s.pkl' % (n, spec), 'rb')); si = int(sys.argv[4]); LIM = float(sys.argv[5]); rng = np.random.default_rng(si); best = None; k = 0
    while time.time()-t0 < LIM:
        a = [(0, 0), (1, 0), (.5, 0), (.75, 0), (.25, 0), (.6, .1), (.9, -.1), (.4, -.1)][si % 8] if k == 0 else (rng.uniform(0, 1.1), rng.uniform(-.3, .3)); k += 1
        sc = lambda p: float(n)**(-a[0]*(len(set(p))-len(p)/2)+a[1]*len(p)/2)                       # at the scalar point A = 1 every moment is 1
        t, G, st, ob, x = solve(n, pats, blocks, tgt, sc, 1e-9, LIM-(time.time()-t0)); print(n, spec, 'a%.2f b%.2f' % a, 't=%.3e obj=%.3e' % (t, ob), st, '%.0fs' % (time.time()-t0), flush=True)
        if 'Solved' in st and (best is None or t > best): best = t; pickle.dump((n, spec, a, t, G, x), open(DIR+r'\l4_%d_%s_%d.pkl' % (n, spec, si), 'wb'))
