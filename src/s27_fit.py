"""Uniform fit: free kernel values  k(n) = n^(e_f - letters) * sum_i z_i phi_i(n)  ;  maximise t with  N_(f,mu)(n) >= t n^(e_f' - |mu|)  at the nodes n_j.
drop = set of (family, mu) forced to 0 (as identities at the nodes).   main: per-n feasibility for several drop sets."""
import os, sys, time, pickle
for v in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'RAYON_NUM_THREADS'): os.environ.setdefault(v, '4')
sys.path.insert(0, r'D:\AutoMath\recht_re4\workspace\pylibs')
import numpy as np, clarabel; from scipy import sparse
from s27_kern import *; import s27_schur as H
EXPO = {'S0': 2, 'Ak': 2, 'T': 0, 'P': 1}            # K_f(u,v) ~ n^(EXPO - letters), letters counted with the marked one
def fall(n): return lambda b, m: float(np.prod([n-b-i for i in range(m)])) if m else 1.
def nodal(n, c, FK, noP=False):
    """linear forms (len(FK)+1 vector) of all block entries N_(f,mu) at n, as functions of the scaled free values"""
    m = len(FK); KK = {f: {} for f in DEG if not (noP and f == 'P')}
    for i, (f, q) in enumerate(FK): v = np.zeros(m+1); v[i] = n**float(EXPO[f]-nlet(q)-(f == 'Ak')); KK[f][q] = v
    one = np.zeros(m+1); one[m] = 1.; eliminate(KK, dict(one=1., n2=float(n*n), cn=c*n, neg=-1., ff=fall(n), inv={1: 1., 2: .5}), 0*one, one*(n-1)/n, one*n*(n-1), -one)
    out = []
    for f in KK:
        for mu, (B, M) in H.table(f == 'Ak').items():
            I = [i for i, (w, _) in enumerate(B) if len(w) <= DEG[f] and (f, w) not in DROPW]
            if not I or n-(f == 'Ak') < sum(mu)+(mu[0] if mu else 0): continue
            r = sum(mu); k = len(I); T = np.zeros((k, k, m+1))
            for a in range(k):
                for b in range(k):
                    for (u, v), pl in M[I[a], I[b]].items(): T[a, b] += H.pev(pl, n)*KK[f][key(u, v)]
            Cb = congr(n, c, f, mu, I, B, M)
            if Cb.shape[1]: out.append((f, mu, I, np.einsum('ia,ijp,jb->abp', Cb, T, Cb)))
    return out, KK
_CG = {}; DROPW = set()      # DROPW: (family, word pattern) removed from the basis
_B2 = {}
def blk2(n, f, c):
    q = (n, f, c if f == 'P' else 0)
    if q not in _B2: _B2[q] = H.blocks2(n, [f], c)
    return _B2[q]
def congr(n, c, f, mu, I, B, M):
    """C with C'NC = scaled coefficient Gram matrix on the complement of its null vector (moment-side scaling of s27_cuts.prob)"""
    kk = (n, f, mu, c if f == 'P' else 0, tuple(I))
    if kk in _CG: return _CG[kk]
    E0 = [e for e in blk2(n, f, c) if e[1] == mu][0]; ps = [E0[2].index((0, i)) for i in I]; E = [[E0[3][a][b] for b in ps] for a in ps]; k = len(I); m = np.array([max(abs(x) for x in E[i][i].values()) for i in range(k)])**.5
    S = np.array([[float(sum(H.pev(pl, n) for (u, v), pl in M[a, b].items() if u == v)) for b in I] for a in I]); Q = np.linalg.pinv(S, rcond=1e-10)*m[None, :]
    M1 = np.array([[float(sum(E[i][j].values())) for j in range(k)] for i in range(k)])/m[:, None]/m[None, :]; w, U = np.linalg.eigh(M1); R = Q@U[:, w < 1e-9]; w, U = np.linalg.eigh(R.T@S@R/max(1e-300, np.abs(R.T@S@R).max()) if R.shape[1] else np.zeros((0, 0)))
    _CG[kk] = R@U[:, w > 1e-9]; return _CG[kk]          # directions that are 0 as functions of words (small n) are dropped
def svec(cones, rows, cols, vals, r, T, tcol, tw):      # T(z) - t*diag(tw) >= 0  ->  s = T(z) - t D
    q = T.shape[0]
    for b in range(q):
        for a in range(b+1):
            v = T[a, b]; nz = np.nonzero(np.abs(v[:-1]) > 1e-15)[0]; ro = r+b*(b+1)//2+a; g = 1. if a == b else 2**.5; rows += [ro]*len(nz); cols += list(nz); vals += list(-v[nz]*g); yield ro, v[-1]*g
            if a == b: rows.append(ro); cols.append(tcol); vals.append(tw)
    cones.append(clarabel.PSDTriangleConeT(q))
def solve(nodes, cf, basis, noP=False, drop=(), tol=1e-9, bound=1e4, tl=100, threads=1):
    """basis(n) -> vector phi(n) of length D.  returns t, coefficient array [free key][D], status"""
    FK = freekeys(not noP); m = len(FK); D = len(basis(nodes[0])); nv = m*D+1; rows, cols, vals, rhs, cones = [], [], [], [], []; r = 0; eq = []
    E = []
    for n in nodes:
        B, KN = nodal(n, cf(n), FK, noP); ph = np.array(basis(n)); E.append((n, B, ph))
        for f in KN:
            for q, v in KN[f].items():
                if any(g == f and w in (jpat(q[0], ())[0], jpat(q[1], ())[0]) for g, w in DROPW): eq.append(np.append(np.outer(v[:-1], ph).ravel(), v[-1])*n**(nlet(q)-EXPO[f]))
        for f, mu, I, T in B:
            if (f, mu) in drop:
                k = T.shape[0]; eq += [np.append(np.outer(T[a, b, :-1], ph).ravel(), T[a, b, -1]) for a in range(k) for b in range(a, k)]
    if eq:
        Q = np.array(eq); 
        for v in Q:
            s = np.abs(v).max()
            if s < 1e-12: continue
            nz = np.nonzero(np.abs(v[:-1]) > 1e-14)[0]; rows += [r]*len(nz); cols += list(nz); vals += list(v[nz]/s); rhs.append(-v[-1]/s); r += 1
        cones.append(clarabel.ZeroConeT(r))
    for n, B, ph in E:
        for f, mu, I, T in B:
            if (f, mu) in drop: continue
            k = T.shape[0]; X = np.concatenate([np.einsum('abi,d->abid', T[:, :, :-1], ph).reshape(k, k, -1), np.zeros((k, k, 1)), T[:, :, -1:]], 2)
            for ro, h in svec(cones, rows, cols, vals, r, X, nv-1, 1.): rhs.append(h)
            r += k*(k+1)//2
    # bound |z| to keep the problem compact
    for i in range(nv-1): rows += [r, r+1]; cols += [i, i]; vals += [1., -1.]; rhs += [bound, bound]; r += 2
    rows.append(r); cols.append(nv-1); vals.append(1.); rhs.append(1.); r += 1; cones.append(clarabel.NonnegativeConeT(2*(nv-1)+1))
    A = sparse.csc_matrix((vals, (rows, cols)), shape=(r, nv)); q = np.zeros(nv); q[-1] = -1.
    st = clarabel.DefaultSettings(); st.verbose = False; st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol; st.max_iter = 200; st.time_limit = float(tl); st.max_threads = threads
    o = clarabel.DefaultSolver(sparse.csc_matrix((nv, nv)), q, A, np.array(rhs), cones, st).solve(); x = np.array(o.x); return x[-1], x[:-1].reshape(m, D), str(o.status), FK
T3 = {('S0', (3,)), ('S0', (2, 1)), ('S0', (1, 1, 1))}; A2 = {('Ak', (2,)), ('Ak', (1, 1))}; S2 = {('S0', (2,)), ('S0', (1, 1))}
if __name__ == '__main__':
    own = lambda n: ((n**.5+1)/2)**.5; dr = {'all': (), 'noS3': T3, 'noS3A2': T3|A2, 'noP': (), 'noP_noS3': T3, 'c1': T3|A2|S2, 'noA2': A2, 'noP_noS3A2': T3|A2}
    for w in sys.argv[2:]:      # margin on the moment-side scale
        for n in map(int, sys.argv[1].split(',')):
            t = time.time(); v = solve([n], own, lambda n: [1.], noP=w.startswith('noP'), drop=dr[w]); print(w, n, 't=%.3e' % v[0], v[2], 'max|z| %.1e' % np.abs(v[1]).max(), '%.1fs' % (time.time()-t), flush=True)
