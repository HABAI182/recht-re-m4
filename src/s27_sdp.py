"""Step 27: fixed-n moment SDP for k = 2 with optional cuts, built from S_n-invariant pair tables (s24_k2_pairblocks).
Scaling T <= n^2.  Localizers (u, v are words; u^r is the reversed word; y = S_n-averaged moments):
 S0: u*v ; Ak: u* A_k v ; T: u*(n^2-T)v ; P: u*(c n-P)v ;
 X : sum h_ab*(n^2 d_(ab),(cd) - A_a A_b A_d A_c) h_cd, index word (a,b)+w   [column X=(A_a A_b): X*X = T <= n^2  =>  X X* <= n^2]
 Y : sum g_a*(c n d_ab - A_a A_b) g_b, index word (a)+w                      [column (A_a): Y*Y = P <= c n   =>  Y Y* <= c n]"""
import os, sys, glob, pickle
for v in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'RAYON_NUM_THREADS'): os.environ.setdefault(v, '4')
sys.path.insert(0, r'D:\AutoMath\recht_re4\workspace\pylibs'); sys.path.insert(0, r'D:\AutoMath\recht_re4\src')
import numpy as np, clarabel
from scipy import sparse
from ncsos_lib import K, canon, pev
from functools import lru_cache
S24 = r'D:\AutoMath\recht_re4\workspace\scratch\s24'
@lru_cache(None)
def load(D, mk): return {mu: (B, M) for f in sorted(glob.glob(S24+r'\pb_%d_%d_*.pkl' % (D, mk))) for mu, B, M in [pickle.load(open(f, 'rb'))]}
RNG = {'S0': (0, 3, 0), 'Ak': (0, 2, 1), 'T': (0, 1, 0), 'P': (0, 2, 0), 'X': (2, 3, 0), 'Y': (1, 3, 0)}     # word lengths, marked
KEEP = None      # optional word filter (family, word) -> bool
def add(d, w, c):
    p = canon(w); d[p] = d.get(p, 0)+c
def inner(d, ul, vl, n, mids, c):
    """d += c * sum over the letters used in mids (0,1,..) of y(ul + mids + vl)"""
    C = sorted(set(ul)|set(vl), key=repr); m = max(mids)+1
    def rec(a, fr, mult):
        if len(a) == m: add(d, tuple(ul)+tuple(a[i] for i in mids)+tuple(vl), c*mult); return
        for x in C+['f%d' % i for i in range(fr)]: rec(a+[x], fr, mult)
        r = n-len(C)-fr
        if r > 0: rec(a+['f%d' % fr], fr+1, mult*r)
    rec([], 0, 1)
def func(fam, u, v, n, c):
    d = {}; r = tuple(reversed(u))
    if fam == 'S0': add(d, r+v, 1)
    elif fam == 'Ak': add(d, r+(K,)+v, 1)
    elif fam == 'T': add(d, r+v, n*n); inner(d, r, v, n, (0, 1, 1, 0), -1)
    elif fam == 'P': add(d, r+v, c*n); inner(d, r, v, n, (0, 0), -1)
    elif fam == 'X':
        if u[:2] == v[:2]: add(d, tuple(reversed(u[2:]))+v[2:], n*n)
        add(d, tuple(reversed(u[2:]))+(u[0], u[1], v[1], v[0])+v[2:], -1)
    elif fam == 'Y':
        if u[0] == v[0]: add(d, tuple(reversed(u[1:]))+v[1:], c*n)
        add(d, tuple(reversed(u[1:]))+(u[0], v[0])+v[1:], -1)
    return d
def blocks(n, fams, c, rng=RNG):
    out = []
    for fam in fams:
        lo, hi, mk = rng[fam]; memo = {}
        for mu, (B, M) in load(3 if mk else 4, mk).items():
            I = [i for i, (w, _) in enumerate(B) if lo <= len(w) <= hi and (KEEP is None or KEEP(fam, w))]
            if not I or n-mk < sum(mu)+(mu[0] if mu else 0): continue
            k = len(I); E = [[None]*k for _ in range(k)]
            for a in range(k):
                for b in range(a, k):
                    d = {}
                    for pt, pl in M[I[a], I[b]].items():
                        x = pev(pl, n)
                        if x == 0: continue
                        if pt not in memo: memo[pt] = func(fam, pt[0], pt[1], n, c)
                        for p, q in memo[pt].items(): d[p] = d.get(p, 0)+x*q
                    E[a][b] = E[b][a] = d
            out.append((fam, mu, [B[i] for i in I], E))
    return out
def solve(n, fams, c, mode='margin', rng=RNG, tol=1e-9, a=(0., 0.), verbose=False):
    """margin: min tgt.y s.t. N'M(y)N >= 0, sum tr(..)=1 (value = largest margin of the dual certificate, >0 feasible).  value: max W with y()=1"""
    blk = blocks(n, fams, c, rng); pats = sorted({p for b in blk for R in b[3] for d in R for p in d}|{(), (0, 1, 1, 0)}, key=lambda p: (len(p), p)); ix = {p: i for i, p in enumerate(pats)}; N = len(pats)
    s = np.array([float(n)**(-a[0]*(len(set(p))-len(p)/2)+a[1]*len(p)/2) for p in pats]); rows, cols, vals = [], [], []; r = 1; cones = [clarabel.ZeroConeT(1)]; tr = np.zeros(N); info = []
    for fam, mu, B, E in blk:
        k = len(B); T = np.zeros((k, k, N))
        for i in range(k):
            for j in range(k):
                for p, q in E[i][j].items(): T[i, j, ix[p]] += float(q)
        M1 = T.sum(2); mx = np.abs(T).max(2).diagonal(); D = mx**-.5; M1 = M1*D[:, None]*D[None]
        if mode == 'margin':
            w, U = np.linalg.eigh(M1); Z = U[:, w < 1e-9]
        else: Z = np.eye(k)
        if Z.shape[1] == 0: continue
        T = np.einsum('ia,ijp,jb->abp', Z*D[:, None], T, Z*D[:, None])*s; q = T.shape[0]; dd = np.maximum(np.abs(T).max(2).diagonal(), 1e-300)**-.5; T = T*dd[:, None, None]*dd[None, :, None]; info.append((fam, mu, B, (Z*D[:, None])*dd, q))
        tr += np.einsum('aap->p', T); I, J = np.triu_indices(q); ii = np.where(I == J, 1, 2**.5)
        # upper triangle column-major
        for a_, b_, m in zip(I, J, ii):
            v = T[a_, b_]; nz = np.nonzero(np.abs(v) > 1e-14)[0]; rows += [r+b_*(b_+1)//2+a_]*len(nz); cols += list(nz); vals += list(-v[nz]*m)
        r += q*(q+1)//2; cones.append(clarabel.PSDTriangleConeT(q))
    cs = np.zeros(N); np.maximum.at(cs, cols, np.abs(vals)); cs = 1/np.maximum(cs, 1e-300); b = np.zeros(r); b[0] = 1; q = np.zeros(N)
    if mode == 'margin': q[ix[()]] = n*(n-1); q[ix[0, 1, 1, 0]] = -n*(n-1); q *= s*cs; row0 = tr*cs
    else: q[ix[0, 1, 1, 0]] = -n*(n-1); q *= s*cs; row0 = np.zeros(N); row0[ix[()]] = cs[ix[()]]
    A = sparse.csc_matrix((np.concatenate([row0, np.array(vals)*cs[cols]]), (np.concatenate([np.zeros(N, int), rows]), np.concatenate([np.arange(N), cols]))), shape=(r, N))
    f = np.abs(q).max(); st = clarabel.DefaultSettings(); st.verbose = verbose; st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol; st.max_iter = 200; st.max_threads = int(os.environ.get("OMP_NUM_THREADS", "1"))
    o = clarabel.DefaultSolver(sparse.csc_matrix((N, N)), q/f, A, b, cones, st).solve(); return o.obj_val*f*(1 if mode == 'margin' else -1), str(o.status), o, info, pats
if __name__ == '__main__':
    import time
    for n in map(int, sys.argv[2].split(',')):
        c = ((n**.5+1)/2)**.5
        for f in sys.argv[1].split('/'):
            t = time.time(); v = solve(n, f.split(','), c, a=(1., 0.)); w = solve(n, f.split(','), c, 'value', a=(1., 0.)); print(n, f, 'margin %.3e' % v[0], v[1], '| value-n(n-1) rel %.2e' % (w[0]/(n*(n-1))-1), w[1], [i[4] for i in v[3]], '%.1fs' % (time.time()-t), flush=True)
