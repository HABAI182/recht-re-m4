"""k=2: S_n-equivariant tuples on C^p (trivial) + C^q (standard rep): A_a = M (PSD, (p+q)x(p+q), on the S_{n-1}-fixed part) + N (PSD q x q) on the rest.
Phi(X0+X1)= trivial: n*Y00 ; standard: n*(Y11+(n-2) N X1 N)/(n-1), Y = M diag(X0,X1) M.   ratio = lam_max(T-Q)/lam_max(T), compared with 1-1/n.  usage: n p q seconds seed"""
import os, sys, time
os.environ['OPENBLAS_NUM_THREADS'] = '1'
import torch; torch.set_num_threads(1); torch.set_default_dtype(torch.float64)
def parts(M, N, n, p, X0, X1):
    q = N.shape[-1]; X = torch.zeros_like(M); X[..., :p, :p] = X0; X[..., p:, p:] = X1; Y = M@X@M; return n*Y[..., :p, :p], n*(Y[..., p:, p:]+(n-2)*N@X1@N)/(n-1)
def ratio(L, R, n, p):
    M = L@L.mT; N = R@R.mT; I0 = torch.eye(p).expand(M.shape[0], p, p); I1 = torch.eye(N.shape[-1]).expand(M.shape[0], N.shape[-1], N.shape[-1]); P = parts(M, N, n, p, I0, I1); T = parts(M, N, n, p, *P)
    M2 = M@M; N2 = N@N; Q = parts(M2, N2, n, p, I0, I1); ev = lambda A: torch.linalg.eigvalsh((A+A.mT)/2)[:, -1]
    t = torch.maximum(ev(T[0]), ev(T[1])); return torch.stack([ev(T[0]-Q[0])/t, ev(T[1]-Q[1])/t], 1)
if __name__ == '__main__':
    n, p, q, T, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]); g = torch.Generator().manual_seed(seed); t0 = time.time(); best = [(-1,), (-1,)]; 
    while time.time()-t0 < T:
        B = 256; L = (torch.randn(B, p+q, p+q, generator=g)*torch.exp(torch.randn(B, p+q, 1, generator=g))).requires_grad_(True); R = (torch.randn(B, q, q, generator=g)*torch.exp(1.5*torch.randn(B, 1, 1, generator=g)-1.5)).requires_grad_(True); opt = torch.optim.Adam([L, R], lr=.03)
        for st in range(1500):
            r = ratio(L, R, n, p); v = torch.cat([r[:B//2, 0], r[B//2:, 1]]); opt.zero_grad(); (-v.sum()).backward(); opt.step()
            if st == 900: opt.param_groups[0]['lr'] = .004
            if time.time()-t0 > T: break
        r = r.detach()
        for s in (0, 1):
            i = int(r[:, s].argmax()); 
            if r[i, s] > best[s][0]: best[s] = (float(r[i, s]), (L[i]@L[i].T).detach().numpy().round(4).tolist(), (R[i]@R[i].T).detach().numpy().round(4).tolist())
    print('n', n, 'p', p, 'q', q, 'target %.8f' % (1-1/n), 'best triv %.8f (excess %.2e) std %.8f (excess %.2e)' % (best[0][0], best[0][0]-1+1/n, best[1][0], best[1][0]-1+1/n), best[0][1:] if best[0][0] > 1-1/n+1e-9 else '', flush=True)
