"""Negative side: minimise the second-order form (s23_k2_face_form) over ALL tuples B, no symmetry imposed, d up to n.
Smallest eigenvalue by shifted inverse iteration (Cholesky), gradient by the eigenvector.
starts: simplex | twosimplex (S_m1 x S_m2, different angles and weights) | rank (extra random rank r part) | random high-dimensional frames.
usage: n kind seconds seed [complex]"""
import os, sys, time, math, json
import torch
import s23_k2_face_form as F
torch.set_default_dtype(torch.float64); dev = 'cuda'
def simplex(m, x, D, off):
    U = torch.linalg.eigh(torch.eye(m)-torch.ones(m, m)/m)[1][:, 1:]*math.sqrt(m/(m-1)); v = torch.zeros(m, D); v[:, 0] = math.sqrt(x); v[:, off:off+m-1] = math.sqrt(1-x)*U; return v
def start(n, kind, rng, r):
    u = lambda a, b: a+(b-a)*float(torch.rand((), generator=rng)); amp = [0., .02, .1, .3, 1.][int(torch.randint(0, 5, (), generator=rng))]
    N = int(torch.randint(1, 4, (), generator=rng)); m = n-N
    if kind == 'simplex' or kind == 'rank': d = m; L = torch.zeros(n, d, r); L[:m, :, 0] = simplex(m, u(.6, 1.6)/math.sqrt(m), d, 1)
    elif kind == 'twosimplex':
        m1 = int(torch.randint(2, m-1, (), generator=rng)); m2 = m-m1; d = m-1; L = torch.zeros(n, d, r); q = math.sqrt(u(.3, 1.)); L[:m1, :, 0] = simplex(m1, u(.5, 2.)/math.sqrt(m), d, 1); L[m1:m, :, 0] = q*simplex(m2, u(.5, 2.)/math.sqrt(m), d, m1)
    else: d = int(torch.randint(6, 31, (), generator=rng)); L = torch.randn(n, d, r, generator=rng)/math.sqrt(d); L[:, 0, 0] += u(0, 1.5); L[m:] *= .05
    return L + amp*torch.randn(*L.shape, generator=rng)*(1. if kind == 'rank' else .3)/math.sqrt(L.shape[1]), dict(N=N, d=L.shape[1], amp=amp)
def low(M, v, sh):
    """smallest eigenpair by shifted inverse iteration; falls back to eigh"""
    I = torch.eye(M.shape[0], device=dev, dtype=M.dtype)
    for _ in range(3):
        c, info = torch.linalg.cholesky_ex(M+sh*I)
        if int(info) == 0: break
        sh = 2*sh+.02
    else: w, V = torch.linalg.eigh(M); return V[:, 0]
    for _ in range(14): v = torch.cholesky_solve(v[:, None], c)[:, 0]; v = v/v.norm()
    return v
def run(n, kind, tl, seed, cplx):
    rng = torch.Generator().manual_seed(seed); t0 = time.time(); out = []
    while time.time()-t0 < tl:
        L, info = start(n, kind, rng, 1 if kind in ('simplex', 'twosimplex') else int(torch.randint(1, 4, (), generator=rng))); L = L.to(dev)
        if cplx: L = L.to(torch.complex128)+.1j*info['amp']*torch.randn_like(L)
        L.requires_grad_(True); opt = torch.optim.LBFGS([L], lr=1, max_iter=60, history_size=20, line_search_fn='strong_wolfe', tolerance_change=1e-12, tolerance_grad=1e-10); st = dict(v=torch.randn(n*L.shape[1], device=dev, dtype=L.dtype), best=9., k=0, first=None); st['v'] /= st['v'].norm(); t1 = time.time()
        def clo():
            opt.zero_grad(); B = F.scaled(L[None], n); G, Di, g, T, W = F.form(B, n, 1e-6); Lc = torch.linalg.cholesky(Di); S = F.bdiag(torch.linalg.inv(Lc)); M = S@G@S.mH; q = torch.linalg.qr(F.bdiag(Lc.mH)@g)[0]; M = (M+2*q@q.mH)[0]; M = (M+M.mH)/2
            with torch.no_grad(): v = low(M.detach(), st['v'], .02); st['v'] = v
            f = (v.conj()@M@v).real; f.backward(); L.grad.nan_to_num_(0., 0., 0.); st['k'] += 1; x = float(f.detach()); st['first'] = x if st['first'] is None else st['first']
            if x < st['best']: st['best'] = x; st['B'] = B[0].detach()
            return f
        try: opt.step(clo)
        except Exception as e: info['err'] = str(e)[:60]
        if 'B' in st:
            B = st['B']; P = (B@B).sum(0); mu = float(F.mu(B[None], n, 1e-9)[0]); nb = torch.linalg.eigvalsh(B)[:, -1]; out.append((mu, st['first'], st['k'], round(float(torch.linalg.eigvalsh(P)[-1])/n, 4), info, int((nb > 1).sum())))
            if out[-1] == min(out, key=lambda z: z[0]): torch.save(B.cpu(), r'D:\AutoMath\recht_re4\workspace\scratch\s23\face_%d_%s_%d.pt' % (n, kind, seed))
    out.sort(key=lambda z: z[0]); print(n, kind, 'complex' if cplx else 'real', 'runs', len(out), 'min mu %.3e' % out[0][0], '| best three:', [(('%.3e' % o[0]), '%.2e' % o[1], *o[2:]) for o in out[:3]], '%.0fs' % (time.time()-t0), flush=True)
if __name__ == '__main__': a = sys.argv; run(int(a[1]), a[2], float(a[3]), int(a[4]), len(a) > 5)
