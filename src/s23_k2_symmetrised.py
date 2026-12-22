"""k = 2: exact S_n-symmetrised search.  Averaging a tuple over S_n (direct sum over permutations) changes neither lam_max(T) nor the top of W,
so WLOG  H = sum_lam C^{m_lam} (x) S^lam,  A_a = sum_mu M_mu (x) 1_{S^mu}  on H restricted to S_{n-1} (branching is multiplicity free), M_mu >= 0 of size sum_{lam > mu} m_lam,
 Phi(X)_lam = (n/dim lam) sum_{mu < lam} dim mu [M_mu X_mu M_mu]_{lam,lam},   X_mu = sum of the X_lam, lam > mu.
Modes:  face   second-order form at A_a = 1 + B_a (see s23_k2_face_form), minimised over the M_mu ; x lives in C^{m_0+m_1}
        full   finite amplitude: maximise lam_max(W_0)/lam_max(T)-(1-1/n)
Shapes are written by their part below the first row: 0,1,2,11,3,21,111.
usage: selftest | face n seconds seed m0 m1 m2 m11 [m3 m21 m111] | full ...   (multiplicities)"""
import sys, time, math, json
import torch
torch.set_default_dtype(torch.float64)
SH = [(), (1,), (2,), (1, 1), (3,), (2, 1), (1, 1, 1)]
def hook(lam):
    N = sum(lam); c = [sum(1 for r in lam if r > j) for j in range(lam[0])] if lam else []; p = 1
    for i, r in enumerate(lam):
        for j in range(r): p *= r-j-1+c[j]-i-1+1
    return math.factorial(N)//p
def full_shape(n, b):
    f = n-sum(b); return None if f < (b[0] if b else 0) else (f,)+tuple(b)
def setup(n, mult):
    lams = [(b, m, hook(full_shape(n, b))) for b, m in zip(SH, mult) if m > 0]; mus = {}
    for i, (b, m, d) in enumerate(lams):                               # remove a box: from the first row, or from a lower row
        lam = full_shape(n, b)
        for r in range(len(lam)):
            nx = lam[r+1] if r+1 < len(lam) else 0
            if lam[r] > nx: mu = tuple(x for x in lam[:r]+(lam[r]-1,)+lam[r+1:] if x); mus.setdefault(mu, []).append(i)
    return lams, [(mu, hook(mu), idx) for mu, idx in mus.items()]
class Prob:
    def __init__(s, n, mult, dev='cpu'):
        s.n = n; s.lams, s.mus = setup(n, mult); s.dev = dev; s.sz = [sum(s.lams[i][1] for i in idx) for _, _, idx in s.mus]; s.npar = sum(k*k for k in s.sz)
        s.mu0 = next(j for j, (mu, _, _) in enumerate(s.mus) if mu == (n-1,)); s.m0 = s.lams[0][1]
    def mats(s, y):
        out = []; o = 0
        for k in s.sz: L = y[:, o:o+k*k].reshape(-1, k, k); o += k*k; out.append(L@L.mT)
        return out
    def restrict(s, X, j): return torch.block_diag(*[X[i] for i in s.mus[j][2]]) if X[0].dim() == 2 else s.bd([X[i] for i in s.mus[j][2]])
    @staticmethod
    def bd(L):
        b = L[0].shape[0]; k = sum(x.shape[1] for x in L); O = torch.zeros(b, k, k, device=L[0].device); o = 0; R = []
        for x in L: q = x.shape[1]; R.append(torch.cat([torch.zeros(b, q, o, device=x.device), x, torch.zeros(b, q, k-o-q, device=x.device)], 2)); o += q
        return torch.cat(R, 1)
    def gather(s, Y):
        """Y_mu matrices -> sum_a (..) as blocks over lam"""
        out = [0.]*len(s.lams)
        for (mu, dm, idx), y in zip(s.mus, Y):
            o = 0
            for i in idx: q = s.lams[i][1]; out[i] = out[i]+(s.n*dm/s.lams[i][2])*y[:, o:o+q, o:o+q]; o += q
        return out
    def PTQ(s, M):
        P = s.gather([m@m for m in M]); T = s.gather([m@s.restrict(P, j)@m for j, m in enumerate(M)]); Q = s.gather([m@m@m@m for m in M]); return P, T, Q
    def tmax(s, T, k=None):
        ev = torch.cat([torch.linalg.eigvalsh(t) for t in T], 1); return ev.max(1)[0] if k is None else (ev.clamp_min(0)/ev.max(1, True)[0].detach()).pow(k).sum(1).pow(1/k)*ev.max(1)[0].detach()
    def face(s, y, k=None, eps=1e-9):
        n = s.n; M = s.mats(y); _, T, _ = s.PTQ(M); f = (n*n/s.tmax(T, k))**.25; M = [m*f[:, None, None] for m in M]; P, T, Q = s.PTQ(M); j = s.mu0; M0 = M[j]; K = M0.shape[1]; q = s.m0; I = torch.eye(K, device=y.device); I0 = torch.eye(q, device=y.device)
        Pr = s.restrict(P, j); C = n*M0[:, :q, :q]; H = n*I+n*(I+M0)@(I+M0); S = I[:q].expand(len(M0), q, K); Y = (I+M0)[:, :q]                         # s = n S x, y = n Y x ; trivial part = first q coordinates
        Z = n*n*S+n*C@Y+n*(M0@Pr)[:, :q]; W = Z-n*(I+M0+M0@M0+M0@M0@M0)[:, :q]; R1 = torch.linalg.inv(n*n*(1+eps)*I0-T[0]); R2 = torch.linalg.inv((n*n-n)*(1+eps)*I0-(T[0]-Q[0]))
        G = n*(H-Pr)-n*n*(S.mT@Y+Y.mT@S)+(n-1)*Z.mT@R1@Z-n*W.mT@R2@W; G = G/n                            # per matrix; metric H
        L = torch.linalg.cholesky(H); Li = torch.linalg.inv(L); g = torch.linalg.qr(L.mT@(I-M0)[:, :, :q])[0]; A = Li@G@Li.mT+2*g@g.mT; return torch.linalg.eigvalsh((A+A.mT)/2)[:, 0], M, P, T, (T[0]-Q[0])
    def full(s, y, k=None):
        M = s.mats(y); P, T, Q = s.PTQ(M); return torch.linalg.eigvalsh(T[0]-Q[0])[:, -1]/s.tmax(T, k)-(1-1/s.n), M, P, T, T[0]-Q[0]
def simplex_face(n, dt=0.):
    """N = 1, m = n-1 simplex family, symmetrised over S_n numerically is not needed here: only the value of the form (from s23_k2_face_form) is compared"""
def optimise(p, mode, y0, it=250, ks=(16, 64, 400)):
    y = y0.clone().requires_grad_(True)
    for k in ks:
        opt = torch.optim.LBFGS([y], lr=1, max_iter=it, history_size=30, line_search_fn='strong_wolfe', tolerance_change=1e-15, tolerance_grad=1e-12)
        def clo():
            opt.zero_grad(); v = p.face(y, k)[0] if mode == 'face' else -p.full(y, k)[0]*1e3; f = v.sum(); f.backward(); y.grad.nan_to_num_(0., 0., 0.); return f
        opt.step(clo)
    with torch.no_grad(): r = p.face(y) if mode == 'face' else p.full(y); return float(r[0][0]), y.detach(), r
def main(mode, n, sec, seed, mult):
    torch.set_num_threads(1); torch.manual_seed(seed); p = Prob(n, mult); t0 = time.time(); res = []
    while time.time()-t0 < sec:
        rk = torch.rand(1, p.npar) < float(torch.rand(()))*.8+.2; y0 = torch.randn(1, p.npar)*rk*torch.exp(torch.randn(1, p.npar)*float(torch.rand(())))
        if mode == 'full' and float(torch.rand(())) < .7:                # near the scalar face: first trivial coordinate decoupled with A = 1
            o = 0
            for j, k in enumerate(p.sz):
                L = y0[0, o:o+k*k].reshape(k, k)
                if j == p.mu0: L[0, :] *= .1*float(torch.rand(())); L[:, 0] *= .1*float(torch.rand(())); L[0, 0] = 1.
                o += k*k
        try: v, y, r = optimise(p, mode, y0)
        except Exception as e: continue
        if v == v: res.append((v if mode == 'face' else -v, y))
    if not res: print(mode, n, mult, 'no runs'); return
    res.sort(key=lambda z: z[0]); y = res[0][1]; r = p.face(y) if mode == 'face' else p.full(y); f = n if mode == 'face' else float(p.tmax(r[3]))**.5
    print(mode, n, 'mult', mult, 'seed', seed, 'runs', len(res), ('min mu' if mode == 'face' else 'max excess'), ['%.3e' % (z[0] if mode == 'face' else -z[0]) for z in res[:4]], 'P_lam/sqrt(T) tops', [round(float(torch.linalg.eigvalsh(q)[0, -1])/f, 3) for q in r[2]], '%.0fs' % (time.time()-t0), flush=True)
    torch.save((n, mult, y), r'D:\AutoMath\recht_re4\workspace\scratch\s23\sym_%s_%d_%s_%d.pt' % (mode, n, ''.join(map(str, mult)), seed))
def selftest():
    """compare with dense matrices: build A_a on R^n-type representations: trivial^{m0} + (R^n)^{q}: C^{m0+q} (x) 1 + C^q (x) std"""
    n = 6; torch.manual_seed(1); p = Prob(n, (3, 2)); y = torch.randn(1, p.npar); M = p.mats(y); j0 = p.mu0; Ms = M[j0][0]; Mt = M[1-j0][0]
    # std vectors: orthonormal basis; S_{n-1}-invariant vector for letter a: e_a-1/n normalised
    U = torch.linalg.eigh(torch.eye(n)-torch.ones(n, n)/n)[1][:, 1:]; A = []
    for a in range(n):
        f = U[a]/U[a].norm(); D = 3+2*(n-1); V = torch.zeros(D, 5); V[:3, :3] = torch.eye(3); R = torch.eye(n-1)-torch.outer(f, f)
        for q in range(2): V[3+q*(n-1):3+(q+1)*(n-1), 3+q] = f
        X = V@Ms@V.T; X[3:, 3:] += torch.kron(Mt, R); A.append(X)
    A = torch.stack(A); P = (A@A).sum(0); T = (A@P@A).sum(0); W = T-(A@A@A@A).sum(0); r = p.PTQ(M); print('dense vs reduced: lam_max(T) %.12f %.12f | top of W on trivial part %.12f %.12f' % (torch.linalg.eigvalsh(T)[-1], p.tmax(r[1])[0], torch.linalg.eigvalsh(W[:3, :3])[-1], torch.linalg.eigvalsh(r[1][0]-r[2][0])[0, -1]))
    # face form against finite differences of the full problem with one more trivial coordinate
    q = Prob(n, (2, 2, 1, 1)); y = torch.randn(1, q.npar); mu, M, P, T, W0 = q.face(y); M = [m*.95 for m in M]; big = Prob(n, (3, 2, 1, 1)); x = torch.randn(4)
    def val(e):
        N = []
        for (mu_, _, idx), m in zip(q.mus, M):
            if mu_ == (n-1,): K = m.shape[1]; X = torch.zeros(1, K+1, K+1); X[0, 0, 0] = 1; X[0, 1:, 0] = e*x; X[0, 0, 1:] = e*x; X[0, 1:, 1:] = m[0]; N.append(X)
            else: N.append(m)
        P, T, Q = big.PTQ(N); return n*((1-1/n)*float(big.tmax(T)[0])-float(torch.linalg.eigvalsh(T[0]-Q[0])[0, -1]))
    e = 1e-3; num = (val(e)+val(-e)-2*val(0.))/(2*e*e)
    M0 = M[q.mu0]; P, T, Q = q.PTQ(M); I = torch.eye(4); I0 = torch.eye(2); Pr = q.restrict(P, q.mu0); C = n*M0[:, :2, :2]; H = n*I+n*(I+M0)@(I+M0); S = I[:2].expand(1, 2, 4); Y = (I+M0)[:, :2]; Z = n*n*S+n*C@Y+n*(M0@Pr)[:, :2]; W = Z-n*(I+M0+M0@M0+M0@M0@M0)[:, :2]
    G = n*(H-Pr)-n*n*(S.mT@Y+Y.mT@S)+(n-1)*Z.mT@torch.linalg.inv(n*n*I0-T[0])@Z-n*W.mT@torch.linalg.inv((n*n-n)*I0-T[0]+Q[0])@W; print('face form %.6f finite difference %.6f' % (float(x@G[0]@x), num), 'W0 top < n^2-n:', bool(torch.linalg.eigvalsh(T[0]-Q[0])[0, -1] < n*n-n))
if __name__ == '__main__':
    if sys.argv[1] == 'selftest': selftest()
    else: main(sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), tuple(map(int, sys.argv[5:])))
