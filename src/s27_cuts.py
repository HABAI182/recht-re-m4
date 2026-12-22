"""General S_n-invariant degree-2 cuts R = P + b S + g S^2/n <= mu n  (valid under T <= n^2), S = sum A_a.
mustar(n,b,g): relaxation bound for sup lam_max(R)/n from Level 3 for the eigenvector eta of R (R eta = mu n eta, R <= mu n).
Level 3 at n with a list of such cuts, |u| <= 2.   PP: u*(c n P - P^2)v, |u| <= 1."""
import sys, time; import s27_sdp as S; from s27_sdp import *
_f = S.func; CUT = {}
def radd(d, ul, vl, n, b, g, c):
    for m, x in (((0, 0), 1.), ((0,), b), ((0, 1), g/n)):
        if x: inner(d, ul, vl, n, m, c*x)
def func(fam, u, v, n, c):
    r = tuple(reversed(u)); d = {}
    if fam in CUT: b, g, mu = CUT[fam]; add(d, r+v, mu*n); radd(d, r, v, n, b, g, -1); return d
    if fam == 'PP': inner(d, r, v, n, (0, 0), c*n); inner(d, r, v, n, (0, 0, 1, 1), -1); return d
    return _f(fam, u, v, n, c)
S.func = func; S.RNG['PP'] = (0, 1, 0); S.RNG['R'] = (0, 2, 0)
def prob(n, fams, c, eqs, obj, a=(0., 0.), tol=1e-9, null=1e-9):
    """min obj.y, trace 1, localizers >= 0, eqs.y = 0"""
    blk = S.blocks(n, fams, c); pats = sorted({p for b in blk for R in b[3] for d in R for p in d}|{p for d in eqs for p in d}|set(obj), key=lambda p: (len(p), repr(p))); ix = {p: i for i, p in enumerate(pats)}; N = len(pats)
    s = np.array([float(n)**(-a[0]*(len(set(p))-len(p)/2)) for p in pats]); r = 1+len(eqs); cones = [clarabel.ZeroConeT(r)]; tr = np.zeros(N); rows, cols, vals = [], [], []
    for fam, mu, B, Em in blk:
        k = len(B); T = np.zeros((k, k, N))
        for i in range(k):
            for j in range(k):
                for p, q in Em[i][j].items(): T[i, j, ix[p]] += float(q)
        D = np.maximum(np.abs(T).max(2).diagonal(), 1e-300)**-.5
        if null: w, U = np.linalg.eigh(T.sum(2)*D[:, None]*D[None]); Z = U[:, w < null]
        else: Z = np.eye(k)
        if not Z.shape[1]: continue
        T = np.einsum('ia,ijp,jb->abp', Z*D[:, None], T, Z*D[:, None])*s; q = T.shape[0]; dd = np.maximum(np.abs(T).max(2).diagonal(), 1e-300)**-.5; T = T*dd[:, None, None]*dd[None, :, None]; tr += np.einsum('aap->p', T)
        for b_ in range(q):
            for a_ in range(b_+1): v = T[a_, b_]; nz = np.nonzero(np.abs(v) > 1e-14)[0]; rows += [r+b_*(b_+1)//2+a_]*len(nz); cols += list(nz); vals += list(-v[nz]*(1 if a_ == b_ else 2**.5))
        r += q*(q+1)//2; cones.append(clarabel.PSDTriangleConeT(q))
    cs = np.zeros(N); np.maximum.at(cs, cols, np.abs(vals)); cs = 1/np.maximum(cs, 1e-300); b = np.zeros(r); b[0] = 1; q = np.zeros(N)
    for p, x in obj.items(): q[ix[p]] += x
    q *= s*cs; R0 = [tr*cs]
    for d in eqs:
        v = np.zeros(N)
        for p, x in d.items(): v[ix[p]] += x
        v *= s*cs; R0.append(v/np.abs(v).max())
    A = sparse.vstack([sparse.csc_matrix(np.array(R0)), sparse.csc_matrix((np.array(vals)*cs[cols], (np.array(rows)-len(R0), cols)), shape=(r-len(R0), N))]).tocsc()
    f = np.abs(q).max(); st = clarabel.DefaultSettings(); st.verbose = False; st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol; st.max_iter = 200; st.max_threads = 1
    o = clarabel.DefaultSolver(sparse.csc_matrix((N, N)), q/f, A, b, cones, st).solve(); return o.obj_val*f, str(o.status), dict(zip(pats, np.array(o.x)*cs*s))
def sup(n, b, g, L=4):
    """max of L(n^2 y - T) subject to R eta = mu n eta is >= 0 iff mu feasible; T-localizer kept so L(n^2-T) >= 0: use the trace-normalised margin with T constraint replaced by T <= n^2; bisect"""
    from ncsos_lib import words
    def feas(mu):
        CUT['R'] = (b, g, mu); E = []
        for u in words(L, False):
            d = {}; add(d, u, mu*n); radd(d, (), u, n, b, g, -1); E.append(d)
        # maximise nothing: is there y != 0 ?  use obj = -y() ; optimum < 0 iff feasible with y() > 0
        v = prob(n, ['S0', 'Ak', 'T', 'R'], 0, E, {(): -1.}, null=0); return v[0], v[1]
    lo, hi = .5, 4.+abs(b)*2+abs(g)*4
    for _ in range(22):
        m = (lo+hi)/2; v = feas(m); ok = v[0] < -1e-6 and 'Infeas' not in v[1]; lo, hi = (m, hi) if ok else (lo, m)
    return lo, hi
if __name__ == '__main__':
    n = int(sys.argv[1])
    for q in sys.argv[2:]:
        b, g = map(float, q.split(',')); t = time.time(); m = sup(n, b, g); print(n, 'R=P%+gS%+gS2/n' % (b, g), 'mu* in %.6f %.6f' % m, 'ref c %.6f' % ((n**.5+1)/2)**.5, '%.0fs' % (time.time()-t), flush=True)
