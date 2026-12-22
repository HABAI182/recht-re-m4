"""Non-perturbative one-orbit family (all n matrices one S_n orbit on R^p (+) R^q x std(n)): best ratio lam(E_wo)/lam(E_wr).
usage: kmin kmax p q"""
from s29_orbit import *
def ratio(LM, LN, n, p, k):
    M = LM @ T(LM); N = LN @ T(LN); q = N.shape[-1]; b = M.shape[:-2]
    c = M.diagonal(dim1=-1, dim2=-2).sum(-1)[..., None, None]; M = M / c; N = N / c
    Xp = torch.eye(p).expand(*b, p, p); Xq = torch.eye(q).expand(*b, q, q); lg = torch.zeros(b)
    al = torch.eye(p).expand(*b, p, p); sg = torch.zeros(*b, q, p); xs = []; lo = torch.zeros(b)
    for j in range(k):
        Z = torch.zeros(*b, p + q, p + q); Z[..., :p, :p] = Xp; Z[..., p:, p:] = Xq
        W = M @ Z @ M; Xp = W[..., :p, :p]; Xq = W[..., p:, p:] / (n - 1) + (n - 2) / (n - 1) * (N @ Xq @ N)
        sc = (torch.diagonal(Xp, dim1=-1, dim2=-2).sum(-1) + torch.diagonal(Xq, dim1=-1, dim2=-2).sum(-1)); Xp = Xp / sc[..., None, None]; Xq = Xq / sc[..., None, None]; lg = lg + sc.log()
        pr = -sg / (n - 1); om = M @ torch.cat([al, pr], -2); xi = om[..., p:, :] - N @ pr
        al = om[..., :p, :]; sg = N @ sg + xi; xs = [N @ v for v in xs] + [xi]
        r = (al.detach() ** 2).sum((-1, -2)).add(1e-300).sqrt(); lo = lo + 2 * r.log(); r = r[..., None, None]
        al = al / r; sg = sg / r; xs = [v / r for v in xs]
    G = T(al) @ al + n / (n - 1) * sum(T(v) @ v for v in xs) - T(sg) @ sg / (n - 1)
    top = torch.maximum(torch.linalg.eigvalsh(Xp)[..., -1], torch.linalg.eigvalsh(Xq)[..., -1])
    return torch.linalg.eigvalsh(G)[..., -1].log() + lo - top.log() - lg
def best(k, n, p, q, R=24, IT=250, seed=0):
    torch.manual_seed(seed)
    LM = 0.3 * torch.randn(R, p + q, p + q); LN = .2 * torch.randn(R, q, q)
    g = torch.rand(R) ; LM[:, 0, 0] += 1; LM[:, p, 0] += g; LN = LN + torch.eye(q) * torch.rand(R, 1, 1)
    P = [LM.requires_grad_(), LN.requires_grad_()]; opt = torch.optim.Adam(P, lr=.03); sch = torch.optim.lr_scheduler.CosineAnnealingLR(opt, IT, 1e-3); b = -9.
    for _ in range(IT):
        opt.zero_grad(); f = ratio(*P, n, p, k); b = max(b, f.nan_to_num(-9).max().item()); (-f.nan_to_num(-9)).sum().backward()
        for v in P: v.grad.nan_to_num_(0, 0, 0)
        opt.step(); sch.step()
    return math.exp(b)
if __name__ == "__main__":
    a, b, p, q = map(int, sys.argv[1:5]); T0 = time.time()
    for k in range(a, b + 1, max(1, int(sys.argv[5]) if len(sys.argv) > 5 else 1)):
        n = k; row = []
        while time.time() - T0 < 55:
            r = best(k, n, p, q); row.append((n, round(r, 6)))
            if r < 1 + 1e-6 and n > k: break
            n += max(1, k // 10)
        print("k", k, row, flush=True)
