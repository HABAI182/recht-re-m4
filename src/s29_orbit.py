"""One S_m-orbit B_a (m=n-2) on V = R^p (+) R^q x std(m), plus the two probes (phi +- eps y)(..)^T, y in R^p.
F>0 <=> second inequality fails for small eps (given Phi^k(I)<=1 on V).
F = (n-k) sum s0_j - (n-1) sum s_j + sum_{i<j<=k-1} (s0_i - 2 m0_{j-i-1}).
Batched: M (...,p+q,p+q), N (...,q,q), y (...,p)."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ.setdefault(v,"1")
import torch, sys, time, math
torch.set_default_dtype(torch.float64); torch.set_num_threads(int(os.environ["OMP_NUM_THREADS"]))
T = lambda A: A.transpose(-1, -2)

def Xseq(M, N, n, p, k):
    m = n - 2; b = M.shape[:-2]; q = N.shape[-1]
    Xp = torch.eye(p).expand(*b, p, p); Xq = torch.eye(q).expand(*b, q, q); out = [(Xp, Xq)]
    for _ in range(k):
        Z = torch.zeros(*b, p + q, p + q); Z[..., :p, :p] = Xp; Z[..., p:, p:] = Xq
        W = M @ Z @ M
        Xp = W[..., :p, :p] * (m / n)
        Xq = (W[..., p:, p:] / (m - 1) + (m - 2) / (m - 1) * (N @ Xq @ N)) * (m / n)
        out.append((Xp, Xq))
    return out

def F(M, N, y, n, p, k):
    m = n - 2; q = N.shape[-1]; b = y.shape[:-1]
    X = Xseq(M, N, n, p, k)
    s = [torch.einsum('...i,...ij,...j', y, X[j][0], y) for j in range(k)]
    al = y; sg = torch.zeros(*b, q); Q = torch.zeros(*b, q, q); s0 = [(y * y).sum(-1)]; m0 = [(y * y).sum(-1)]
    for j in range(k - 1):
        pr = -sg / (m - 1)
        om = torch.einsum('...ij,...j->...i', M, torch.cat([al, pr], -1))
        xi = om[..., p:] - torch.einsum('...ij,...j->...i', N, pr)
        al = om[..., :p]; sg = torch.einsum('...ij,...j->...i', N, sg) + xi
        Q = N @ Q @ N + xi[..., :, None] * xi[..., None, :]
        s0.append((al * al).sum(-1) + m / (m - 1) * Q.diagonal(dim1=-1, dim2=-2).sum(-1) - (sg * sg).sum(-1) / (m - 1))
        m0.append((al * y).sum(-1))
    f = (n - k) * sum(s0) - (n - 1) * sum(s)
    for j in range(k):
        for i in range(j): f = f + s0[i] - 2 * m0[j - i - 1]
    return f, X[k]

def normalise(LM, LN, y, n, p, k):
    M = LM @ T(LM); N = LN @ T(LN); y = y / y.norm(dim=-1, keepdim=True)
    Xp, Xq = Xseq(M, N, n, p, k)[k]
    t = torch.maximum(torch.linalg.eigvalsh(Xp)[..., -1], torch.linalg.eigvalsh(Xq)[..., -1])
    c = t ** (-1 / (2 * k)); c = c[..., None, None]
    return M * c, N * c, y

def optimise(k, n, p, q, R=64, IT=3000, seed=0, lr=0.02, start=None, verbose=False):
    torch.manual_seed(seed)
    if start is None:
        sc = torch.exp(torch.randn(R, p + q, 1) * 1.5)
        LM = torch.randn(R, p + q, p + q) * sc; LN = torch.randn(R, q, q) * torch.exp(-3 * torch.rand(R, 1, 1)); y = torch.randn(R, p)
    else: LM, LN, y = [v.clone() for v in start]
    P = [v.requires_grad_() for v in (LM, LN, y)]
    opt = torch.optim.Adam(P, lr=lr); sch = torch.optim.lr_scheduler.CosineAnnealingLR(opt, IT, lr / 100)
    bf = torch.full((LM.shape[0],), -1e18); bp = [v.detach().clone() for v in P]
    for it in range(IT):
        opt.zero_grad(); f, _ = F(*normalise(*P, n, p, k), n, p, k)
        g = f.detach(); up = g > bf; bf = torch.where(up, g, bf)
        for a, v in zip(bp, P): a[up] = v.detach()[up]
        loss = -(torch.sign(f) * torch.log1p(f.abs())).sum(); loss.backward()
        for v in P: v.grad.nan_to_num_(0, 0, 0)
        opt.step(); sch.step()
    i = bf.argsort(descending=True)
    return bf[i], [v[i] for v in bp]

if __name__ == "__main__" and sys.argv[1] == "check":
    sys.argv = sys.argv[:1]
    from s29_second_order import wo_q, wr_parts
    torch.manual_seed(1)
    for k, n, p, q in ((2, 7, 2, 1), (3, 7, 2, 2), (4, 6, 1, 1), (3, 6, 3, 1)):
        m = n - 2; LM = torch.randn(1, p + q, p + q); LN = torch.randn(1, q, q); y = torch.randn(1, p)
        M, N, y = normalise(LM, LN, y, n, p, k); f, X = F(M, N, y, n, p, k)
        M, N, y = M[0], N[0], y[0]; d = p + q * m; B = torch.zeros(n, d, d); Y = torch.zeros(n, d)
        J = torch.eye(m) - 1 / m
        for a in range(m):
            fa = J[a] / J[a].norm(); G = torch.zeros(d, p + q); G[:p, :p] = torch.eye(p)
            for c in range(q): G[p + c * m:p + (c + 1) * m, p + c] = fa
            B[a] = G @ M @ G.T; B[a, p:, p:] += torch.kron(N, J - torch.outer(fa, fa))
        Y[m, :p] = y; Y[m + 1, :p] = -y
        qw, t, Xk = wr_parts(B, Y, k); g = wo_q(B, Y, k) - qw
        print(k, n, p, q, "F/(n(n-1)/2)=", (f[0] * 2 / (n * (n - 1))).item(), "dense", g.item(), "t", t.abs().max().item(), "top", torch.linalg.eigvalsh(Xk)[-1].item())
elif __name__ == "__main__":
    k, p, q, R, IT = map(int, sys.argv[1:6])
    for n in map(int, sys.argv[6].split(",")):
        t0 = time.time(); bf, bp = optimise(k, n, p, q, R, IT, seed=n)
        torch.save([v[:4] for v in bp], f"workspace/s29_scratch/orb_k{k}_n{n}_p{p}q{q}.pt")
        print(f"k={k} n={n} p={p} q={q}: " + " ".join(f"{v:.4f}" for v in bf[:5].tolist()), f"{time.time()-t0:.0f}s", flush=True)
