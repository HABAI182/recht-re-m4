"""Second-order functional around A_a = phi phi^T (+) B_a, coupling eps*y_a.
q(word) = |u_k|^2 + 2 sum_j y_{b_j}.u_{j-1},  u_j = y_{b_j} + B_{b_j} u_{j-1}, b_1 = matrix acting first (outermost).
gap = E_distinct q - E_all q ; the second inequality fails near the base if gap>0, Phi^k(I)<1 on V and t_wr=0."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ.setdefault(v,"4")
import itertools, math, sys, time
import torch
torch.set_default_dtype(torch.float64)
torch.set_num_threads(4)

def wr_parts(B, y, k):
    n, d = y.shape
    mu = B.mean(0); yb = y.mean(0)
    X = [torch.eye(d, device=y.device)]
    for _ in range(k):
        X.append((B @ X[-1] @ B).mean(0))
    m = torch.zeros(d, device=y.device); M = torch.zeros(d, d, device=y.device); lin = 0.
    for _ in range(k):
        lin = lin + 2 * (yb @ m)
        c = torch.einsum('ai,aj->ij', y, B @ m) / n
        M = (B @ M @ B).mean(0) + (y.T @ y) / n + c + c.T
        m = yb + mu @ m
    q = torch.trace(M) + lin
    t = torch.zeros(d, device=y.device)
    for i in range(k, 0, -1):
        t = mu @ t + yb + torch.einsum('aij,aj->i', B, y @ X[k - i]) / n
    return q, t, X[k]

def wo_q(B, y, k):
    n, d = y.shape
    dev = y.device
    u = y.clone(); lin = torch.zeros(n, device=dev); w = torch.ones(n, device=dev)
    idx = torch.arange(n, device=dev)[:, None]
    for j in range(1, k):
        m = u.shape[0]
        lin2 = lin[:, None] + 2 * (u @ y.T)
        mask = (idx[:, :, None] != torch.arange(n, device=dev)).all(1)
        keep = mask.nonzero()
        if j < k - 1:
            un = (torch.einsum('aij,mj->mai', B, u) + y[None])
            u = un[keep[:, 0], keep[:, 1]]; lin = lin2[keep[:, 0], keep[:, 1]]
            idx = torch.cat([idx[keep[:, 0]], keep[:, 1:]], 1)
        else:
            un = torch.einsum('aij,mj->mai', B, u) + y[None]
            tot = (un ** 2).sum(-1) + lin2
            return tot[mask].mean()
    return (u ** 2).sum(-1).mean()

def gap(B, y, k):
    q, t, Xk = wr_parts(B, y, k)
    return wo_q(B, y, k) - q, t, Xk

if __name__ == "__main__":  # dense check
    torch.manual_seed(0)
    for k in (2, 3, 4):
        n, d = 5, 3
        L = torch.randn(n, d, 2); B = L @ L.transpose(1, 2); B = B / 6
        y = torch.randn(n, d); s = torch.randn(n, d)
        res = []
        for eps in (1e-3, 5e-4):
            A = torch.zeros(n, d + 1, d + 1); A[:, 0, 0] = 1; A[:, 0, 1:] = eps * y; A[:, 1:, 0] = eps * y
            A[:, 1:, 1:] = B
            def word(w):
                P = torch.eye(d + 1)
                for a in w: P = A[a] @ P
                return (P.T @ P)
            al = sum(word(w) for w in itertools.product(range(n), repeat=k)) / n ** k
            pe = list(itertools.permutations(range(n), k)); wo = sum(word(w) for w in pe) / len(pe)
            res.append((((wo - al)[0, 0]) / eps ** 2).item()); tnum = al[0, 1:] / eps
        g, t, X = gap(B, y, k)
        print(k, res, g.item(), (tnum - t).abs().max().item(), (al[1:, 1:] - X).abs().max().item())
