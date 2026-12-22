"""Unstructured maximisation of the second-order gap. usage: k n d r restarts iters seed init"""
import sys, time, math, json
from s29_second_order import *
k, n, d, r, R, IT, seed = map(int, sys.argv[1:8]); init = sys.argv[8] if len(sys.argv) > 8 else "rand"
dev = "cuda" if torch.cuda.is_available() else "cpu"
def build(p):
    L, y, a = p
    B = L @ L.transpose(1, 2)
    with torch.enable_grad():
        X = torch.eye(d, device=dev)
        for _ in range(k): X = (B @ X @ B).mean(0)
        s = torch.linalg.eigvalsh(X)[-1]
        rho = 1 - torch.sigmoid(a) * .5
        B = B * (rho / s) ** (1 / (2 * k))
    return B, y / ((y ** 2).sum(1).mean()).sqrt()
def obj(p):
    B, y = build(p)
    g, t, Xk = gap(B, y, k)
    pen = t @ torch.linalg.solve(torch.eye(d, device=dev) - Xk, t)
    return n * (g - pen), g, pen
best = (-9e9, None)
for rs in range(R):
    torch.manual_seed(seed + rs)
    L = torch.randn(n, d, r, device=dev) * 0.3
    if init == "sparse": L = L * (torch.rand_like(L) < 0.15) * 3
    y = torch.randn(n, d, device=dev)
    if init == "sparse": y = y * (torch.rand(n, 1, device=dev) < 0.3) + .05 * y
    p = [L.requires_grad_(), y.requires_grad_(), torch.zeros((), device=dev, requires_grad=True)]
    opt = torch.optim.Adam(p, lr=0.03); sch = torch.optim.lr_scheduler.CosineAnnealingLR(opt, IT, 1e-4)
    t0 = time.time()
    for it in range(IT):
        opt.zero_grad(); f, g, pen = obj(p); (-f).backward(); opt.step(); sch.step()
        if it % (IT // 4) == 0: print("  ", it, f.item(), flush=True)
    print(f"k={k} n={n} d={d} r={r} seed={seed+rs} n*gap={f.item():.5f} pen={pen.item()*n:.2e} {time.time()-t0:.0f}s", flush=True)
    if f.item() > best[0]:
        best = (f.item(), [q.detach().cpu() for q in p]); torch.save(best, f"workspace/s29_scratch/free_k{k}_n{n}_d{d}_r{r}_{init}.pt")
