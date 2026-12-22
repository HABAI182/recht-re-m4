"""Second-order form at the extremal face A_a = 1 + B_a (direct sum) for k = 2, for ARBITRARY B_a (no symmetry).
Perturbation A_a = [[1, e x_a^*],[e x_a, B_a]].  e^2 coefficient of n*[(1-1/n) lam_max(T) - lam_max(W)] = <x, G x> with
 G_ab = d_ab (n + n(1+B_a)^2 - P) - (2+B_a+B_b) + (n-1) Z_a^*(n^2-T)^-1 Z_b - n W_a^*(n^2-n-W)^-1 W_b,
 Z_a = n + C(1+B_a) + B_a P,  W_a = Z_a - (1+B_a+B_a^2+B_a^3),  C = sum B_a.   Gauge zero: x_a = (1-B_a)h.
G has a negative direction for some B with T_B <= n^2  =>  counterexamples near that face.
usage: selftest | search n d seconds [batch] [complex]"""
import os, sys, time, json
import torch
torch.set_default_dtype(torch.float64)
def form(B, n, eps=1e-7):
    """B: (batch, n, d, d) hermitian PSD, T_B <= n^2.  returns G (batch, nd, nd), metric M, gauge vectors (nd, d), T"""
    b, _, d, _ = B.shape; I = torch.eye(d, dtype=B.dtype, device=B.device); B2 = B@B; P = B2.sum(1); C = B.sum(1); T = (B@P[:, None]@B).sum(1); Q = (B2@B2).sum(1)
    Z = n*I + C[:, None]@(I+B) + B@P[:, None]; W = Z - (I+B+B2+B2@B)
    R1 = torch.linalg.inv(n*n*(1+eps)*I-T); R2 = torch.linalg.inv((n*n-n)*(1+eps)*I-(T-Q))
    Zf = Z.permute(0, 2, 1, 3).reshape(b, d, n*d); Wf = W.permute(0, 2, 1, 3).reshape(b, d, n*d)
    G = (n-1)*Zf.mH@R1@Zf - n*Wf.mH@R2@Wf
    one = I.repeat(1, n).expand(b, d, n*d); Y = (I+B).permute(0, 2, 1, 3).reshape(b, d, n*d); X = one.mH@Y.to(B.dtype); G = G - X - X.mH
    Di = n*I + n*(I+B)@(I+B); G = G + torch.block_diag_batch(Di-P[:, None]) if hasattr(torch, 'block_diag_batch') else G + bdiag(Di-P[:, None])
    return G, Di, (I-B).reshape(b, n*d, d), T, T-Q
def bdiag(D):
    b, n, d, _ = D.shape; O = torch.zeros(b, n, d, n, d, dtype=D.dtype, device=D.device); i = torch.arange(n, device=D.device); O[:, i, :, i, :] = D.transpose(0, 1); return O.reshape(b, n*d, n*d)
def mu(B, n, eps=1e-7):
    """smallest eigenvalue of G relative to diag(n + n(1+B_a)^2), gauge directions lifted"""
    G, Di, g, T, W = form(B, n, eps); b, N, d, _ = Di.shape
    L = torch.linalg.cholesky(Di); Li = torch.linalg.inv(L); S = bdiag(Li); M = S@G@S.mH          # x = Li^* w
    q = torch.linalg.qr(bdiag(L.mH)@g)[0]; M = M + 2*q@q.mH; return torch.linalg.eigvalsh((M+M.mH)/2)[:, 0]
def scaled(Lr, n):
    B = Lr@Lr.mH; P = (B@B).sum(1); T = (B@P[:, None]@B).sum(1); t = torch.linalg.eigvalsh(T)[:, -1]; return B*((n*n/t)**.25)[:, None, None, None]
def selftest():
    torch.manual_seed(0); worst = []
    for n, d in ((4, 2), (5, 3), (7, 2)):
        L = torch.randn(1, n, d, d, dtype=torch.complex128); B = scaled(L, n)*.9; G, Di, g, T, W = form(B, n, 0.); x = torch.randn(n*d, dtype=torch.complex128); r = []
        gz = float((G[0]@g[0]).abs().max()/G.abs().max()); val = float((x.conj()@G[0]@x).real)
        def lam(e):
            A = torch.zeros(n, d+1, d+1, dtype=torch.complex128); A[:, 0, 0] = 1; X = x.reshape(n, d)*e; A[:, 1:, 0] = X; A[:, 0, 1:] = X.conj(); A[:, 1:, 1:] = B[0]
            P = (A@A).sum(0); T = (A@P@A).sum(0); Q = (A@A@A@A).sum(0); return n*((1-1/n)*torch.linalg.eigvalsh(T)[-1]-torch.linalg.eigvalsh(T-Q)[-1])
        e = 1e-3; num = float((lam(e)+lam(-e)-2*lam(0.))/(2*e*e)); print('n', n, 'd', d, 'W_B top below n^2-n:', bool(torch.linalg.eigvalsh(W)[0, -1] < n*n-n), 'gauge residual %.1e' % gz, 'form %.8f finite difference %.8f' % (val, num))
def search(n, d, sec, batch=24, cplx=False, seed=0):
    dev = 'cuda'; torch.manual_seed(seed); t0 = time.time(); res = []; dt = torch.complex128 if cplx else torch.float64
    while time.time()-t0 < sec:
        w = torch.exp(1.2*torch.randn(batch, n, 1, 1, device=dev))*(torch.rand(batch, n, 1, 1, device=dev) < torch.rand(batch, 1, 1, 1, device=dev)*.9+.1); sp = torch.exp(-torch.rand(batch, 1, 1, 1, device=dev)*4*torch.arange(d, device=dev).view(1, 1, 1, d))
        L0 = (torch.randn(batch, n, d, d, device=dev, dtype=dt)+2*torch.rand(batch, 1, 1, 1, device=dev)*torch.randn(batch, 1, d, d, device=dev, dtype=dt))*sp*w+1e-3; L = L0.clone().requires_grad_(True); lo = torch.full((batch,), 9., device=dev)
        opt = torch.optim.Adam([L], lr=.03); s = 0; k = 0
        for k in range(300):
            if time.time()-t0 > sec: break
            B = scaled(L, n); m = mu(B, n, 1e-5); opt.zero_grad(); m.sum().backward(); L.grad.nan_to_num_(0., 0., 0.); opt.step(); lo = torch.minimum(lo, m.detach().nan_to_num(9.)); 
            for g in opt.param_groups: g['lr'] = .03*(1-k/300)+1e-3
        i = int(m.detach().nan_to_num(9.).argmin()); B = scaled(L, n)[i].detach(); P = (B@B).sum(0); res.append((float(lo.min()), float(m[i]), float(torch.linalg.eigvalsh(P)[-1]/n), [round(float(z), 3) for z in torch.linalg.eigvalsh(B)[:, -1].sort(descending=True)[0][:6]]))
    res.sort(); print('n', n, 'd', d, 'complex' if cplx else 'real', 'rounds', len(res), 'steps/round', k+1, 'min mu %.3e' % res[0][0], 'final %.3e' % res[0][1], 'P/n %.4f' % res[0][2], 'top |B_a|', res[0][3], '%.0fs' % (time.time()-t0), flush=True)
if __name__ == '__main__':
    if sys.argv[1] == 'selftest': selftest()
    else: a = sys.argv; search(int(a[2]), int(a[3]), float(a[4]), int(a[5]) if len(a) > 5 else 24, len(a) > 6 and a[6] == 'complex')
