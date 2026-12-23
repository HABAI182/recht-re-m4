"""Analytic centre of the certificate set (log-det Newton in the affine space of the identity), then exact rounding.   usage: d e words marks p,p,..  [iterations]"""
from s31_k2_pos_exact import *; import scipy.linalg as sl
def project(U):
    G = U.E@U.E.T; w, V = np.linalg.eigh(G); k = w > 1e-13*w[-1]; V = V[:, k]; w = w[k]
    for _ in range(3): U.x -= U.E.T@(V@((V.T@(U.E@U.x-U.eq))/w))
def exact_base(X, p=60):
    """replace the float solution by an exact one near it"""
    U = X.U; q, X.piv = solve_exact(X, power_basis(X, U.x), p, getattr(X, 'piv', None)); set_float(X, q); return q
def set_float(X, q):
    U = X.U
    for B, bl, (o_, m, st), g, o in zip(X.M.blocks, to_bern(X, q), U.P.off, U.deg, U.off):
        k = m*(m+1)//2; sc = X.cab[2] if B['f'] == 'P' else 1
        for r in range(g+1): U.x[o+r*k:o+(r+1)*k] = [float(bl[r][i][j]*sc*Fr(35**g, 2**(g-r)*37**r)) for j in range(m) for i in range(j+1)]
def center(U, wall=60., eps0=None, log=False, zero=(), X=None):
    project(U)
    if X: exact_base(X); print('exact base: residual %.1e' % np.abs(U.E@U.x-U.eq).max(), 'pivots', len(X.piv), flush=True)
    u, s, vt = np.linalg.svd(U.E, full_matrices=True); rk = int((s > 1e-9*s[0]).sum()); N = vt[rk:].T; f = N.shape[1]; print('rank', rk, 'free', f, 'sv', s[rk-1]/s[0], s[rk]/s[0] if rk < len(s) else 0, flush=True); bl = []; x = U.x
    for B, (q, m, st), g, o in zip(U.P.M.blocks, U.P.off, U.deg, U.off):
        k = m*(m+1)//2; I = np.array([[max(i, j)*(max(i, j)+1)//2+min(i, j) for j in range(m)] for i in range(m)])
        for r in range(g+1):
            if (B['f'], B['mu'], B['h'], r) in zero: assert np.abs(x[o+r*k:o+(r+1)*k]).max() < 1e-9; continue
            D = np.zeros((m*m, f)); D = N[o+r*k:o+(r+1)*k][I.ravel()]; bl.append((o+r*k, m, I, D.reshape(m, m, f)))
    y = np.zeros(f); t0 = time.time()
    def mats(y): z = x+N@y; return [z[o:o+m*(m+1)//2][I] for o, m, I, D in bl]
    def phi(y, s):
        v = 0
        for A in mats(y):
            try: v -= 2*np.log(np.diag(np.linalg.cholesky(A+s*np.eye(len(A))))).sum()
            except np.linalg.LinAlgError: return np.inf
        return v
    scale = [1.]*len(bl)
    def newton(y, s, tau, var):
        """one damped Newton step for tau*s - sum log det(A + s) ; s is a variable if var"""
        Ws, Is = [], []
        for A, (o, m, I, D) in zip(mats(y), bl):
            L = np.linalg.cholesky(A+s*np.eye(m)); Li = sl.solve_triangular(L, np.eye(m), lower=True); W = np.einsum('ia,abf->ibf', Li, D, optimize=True); W = np.einsum('ibf,jb->ijf', W, Li, optimize=True); iu = np.triu_indices(m); sc = np.where(iu[0] == iu[1], 1., 2**.5)
            Ws.append(np.column_stack([W[iu], (Li@Li.T)[iu]] if var else [W[iu]])*sc[:, None]); Is.append(np.eye(m)[iu])
        W = np.vstack(Ws); I_ = np.concatenate(Is); F = W.shape[1]; d = np.sqrt((W*W).sum(0)); d[d == 0] = 1; R = np.linalg.qr(np.vstack([W/d, 1e-10*np.eye(F)]), mode='r'); g = W.T@I_
        if var: g[-1] -= tau
        step = sl.solve_triangular(R, sl.solve_triangular(R, g/d, trans='T'))/d; dec = g@step; ds = step[-1] if var else 0.; dy = step[:f]; a = 1.; p0 = tau*s*var+phi(y, s)
        while a > 1e-7 and not tau*(s+a*ds)*var+phi(y+a*dy, s+a*ds) <= p0+1e-10*abs(p0): a /= 2
        return (y+a*dy, s+a*ds, dec, a) if a > 1e-7 else (y, s, dec, 0.)
    lo = min(np.linalg.eigvalsh(A)[0] for A in mats(y)); s = 2*max(0, -lo)+1e-7; tau = 3e6; it = 0; nm = sum(m for _, m, _, _ in bl); phase = 1
    while time.time()-t0 < wall:
        y, s, dec, a = newton(y, s, tau, phase == 1); it += 1
        if log: mn = min(np.linalg.eigvalsh(A)[0] for A in mats(y)); print(it, 'phase', phase, 's %.2e' % s, 'tau %.0e' % tau, 'dec %.1e' % dec, 'a %.2g' % a, 'min eig %.2e' % mn, '%.0fs' % (time.time()-t0), flush=True)
        if phase == 1:
            if s < 0: phase = 2; s = 0.; tau = 0; continue
            if dec < 1 or a == 0: 
                if nm/tau < s/20: print('phase I: optimal s about %.2e, infeasible' % (s-nm/tau), flush=True); break
                tau *= 4
        elif dec < .1 or a == 0: break
    U.x = x+N@y
    if not X: project(U)
    return min(np.linalg.eigvalsh(A)[0] for A in mats(y)), it
def analyse(X, q):
    A = to_bern(X, q); bad = []; zer = 0
    for B, bl in zip(X.M.blocks, A):
        for r, C in enumerate(bl): ok, zz = ldl_ok(C); zer += zz; bad += [] if ok else [(B['f'], B['mu'], B['h'], r)]
    den = 1
    for v in q: den = lcm(den, v.denominator)
    return A, bad, zer, v2(den), den >> v2(den), max(abs(int(v*den)).bit_length() for v in q)
if __name__ == '__main__':
    t0 = time.time(); X = Exact(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]); ps = list(map(int, sys.argv[5].split(','))); U = X.U; U.solve(); print('t %.3e' % U.t, U.status, '%.0fs' % (time.time()-t0), flush=True)
    r = center(U, 40., log='log' in sys.argv, X=X); print('centre min eig %.2e, iterations %d, %.0fs' % (*r, time.time()-t0), flush=True); pickle.dump((sys.argv[1:], X.cab, U.x), open(SCR+r'\cen_%s.pkl' % '_'.join(sys.argv[1:5]), 'wb')); z = power_basis(X, U.x); piv = X.piv
    for p in ps:
        q, piv = solve_exact(X, z, p, piv); A, bad, zer, e2, odd, bits = analyse(X, q); print('p', p, 'dev %.1e' % max(abs(float(q[i])-z[i]) for i in range(len(z))), 'den 2^%d*%d' % (e2, odd), 'bits', bits, 'not PSD', bad[:6], len(bad), 'zero pivots', zer, '%.0fs' % (time.time()-t0), flush=True)
        if not bad: pickle.dump((sys.argv[1:], X.cab, p, q), open(SCR+r'\ex_%s.pkl' % '_'.join(sys.argv[1:5]), 'wb')); break
