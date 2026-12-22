"""Level 3 with the eigenvector trick.  Scale so that lam_max(W) = w = n(n-1), W psi = w psi.  Valid data for the state psi:
  W-localizer  u*(w-W)v >= 0 (|u|,|v| <= 1)   and   L(u*(w-W)) = 0  (|u| <= 2).
If T <= tau n^2 with tau < 1 then L(n^2-T) > 0; so 'max L(n^2-T) = 0' over the relaxation proves lam_max(T) >= n^2.
margin = min -(n^2 y() - L(T)) over M(y) >= 0, trace 1 (> 0 : strictly feasible certificate).  usage: opts n,n,..  opts subset of letters P,W,E,3 (E = eigen equations)"""
import sys, time; import s27_sdp as S; from s27_sdp import *
def wsum(d, ul, vl, n, c):                 # sum_{a != b} y(ul b a a b vl)
    inner(d, ul, vl, n, (0, 1, 1, 0), c); inner(d, ul, vl, n, (0, 0, 0, 0), -c)
_f = S.func
def func(fam, u, v, n, c):
    if fam != 'W': return _f(fam, u, v, n, c)
    d = {}; r = tuple(reversed(u)); add(d, r+v, n*(n-1)); wsum(d, r, v, n, -1); return d
S.func = func; S.RNG['W'] = (0, 1, 0)
def eqs(n, L):
    out = []
    for u in [(), (0,), (0, 0), (0, 1)]:
        if len(u) <= L: d = {}; add(d, u, n*(n-1)); wsum(d, u, (), n, -1); out.append(d)
    return out
def run(n, opts, c, a=(0., 0.), tol=1e-9, L=2, null=1e-9):
    fams = ['S0', 'Ak', 'T']+[x for x in 'PW' if x in opts]; blk = S.blocks(n, fams, c); E = eqs(n, L) if 'E' in opts else []
    obj = {}; add(obj, (), -n*n); inner(obj, (), (), n, (0, 1, 1, 0), 1)
    if not E: obj = {(): n*(n-1), (0, 1, 1, 0): -n*(n-1)}
    pats = sorted({p for b in blk for R in b[3] for d in R for p in d}|{p for d in E for p in d}|set(obj), key=lambda p: (len(p), p)); ix = {p: i for i, p in enumerate(pats)}; N = len(pats)
    s = np.array([float(n)**(-a[0]*(len(set(p))-len(p)/2)) for p in pats]); vecs = []; r = 1+len(E); cones = [clarabel.ZeroConeT(r)]; tr = np.zeros(N); rows, cols, vals = [], [], []; sizes = []
    for fam, mu, B, Em in blk:
        k = len(B); T = np.zeros((k, k, N))
        for i in range(k):
            for j in range(k):
                for p, q in Em[i][j].items(): T[i, j, ix[p]] += float(q)
        D = np.maximum(np.abs(T).max(2).diagonal(), 1e-300)**-.5; w, U = np.linalg.eigh(T.sum(2)*D[:, None]*D[None]); Z = U[:, w < null]
        if not Z.shape[1]: continue
        T = np.einsum('ia,ijp,jb->abp', Z*D[:, None], T, Z*D[:, None])*s; q = T.shape[0]; dd = np.maximum(np.abs(T).max(2).diagonal(), 1e-300)**-.5; T = T*dd[:, None, None]*dd[None, :, None]; tr += np.einsum('aap->p', T); sizes.append((fam, mu, q))
        for b_ in range(q):
            for a_ in range(b_+1): v = T[a_, b_]; nz = np.nonzero(np.abs(v) > 1e-14)[0]; rows += [r+b_*(b_+1)//2+a_]*len(nz); cols += list(nz); vals += list(-v[nz]*(1 if a_ == b_ else 2**.5))
        r += q*(q+1)//2; cones.append(clarabel.PSDTriangleConeT(q))
    cs = np.zeros(N); np.maximum.at(cs, cols, np.abs(vals)); cs = 1/np.maximum(cs, 1e-300); b = np.zeros(r); b[0] = 1; q = np.zeros(N)
    for p, x in obj.items(): q[ix[p]] += x
    q *= s*cs; R0 = [tr*cs]
    for d in E:
        v = np.zeros(N)
        for p, x in d.items(): v[ix[p]] += x
        v *= s*cs; R0.append(v/np.abs(v).max())
    A = sparse.vstack([sparse.csc_matrix(np.array(R0)), sparse.csc_matrix((np.array(vals)*cs[cols], (np.array(rows)-len(R0), cols)), shape=(r-len(R0), N))]).tocsc()
    f = np.abs(q).max(); st = clarabel.DefaultSettings(); st.verbose = False; st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol; st.max_iter = 200; st.max_threads = 1
    o = clarabel.DefaultSolver(sparse.csc_matrix((N, N)), q/f, A, b, cones, st).solve(); return o.obj_val*f, str(o.status), sizes
if __name__ == '__main__':
    for n in map(int, sys.argv[2].split(',')):
        c = ((n**.5+1)/2)**.5
        for op in sys.argv[1].split('/'):
            t = time.time(); r = [run(n, op, c, a=(x, 0.)) for x in (0., .5, 1.)]; print(n, op, ' '.join('%.3e/%s' % (v[0], v[1][:6]) for v in r), '%.1fs' % (time.time()-t), flush=True)
