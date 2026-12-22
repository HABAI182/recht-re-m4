"""Chain start at large n, continuation downwards. usage: k p q IT n0 factor"""
import sys
from s29_orbit import *
k, p, q, IT, n0 = map(int, sys.argv[1:6]); fac = float(sys.argv[6])
torch.manual_seed(0)
R = 256
def chain_start(n):
    # H = sum c h_i h_i^T on z0..z_{p-1}; plus beta v v^T, v = x z_{p-1} + f
    c = torch.exp(torch.empty(R).uniform_(math.log(.003), math.log(.5)))
    r = torch.exp(torch.empty(R, max(p - 1, 1), 1).uniform_(-1.5, 1.5))
    x = torch.exp(torch.empty(R).uniform_(math.log(3 / n ** .5), 0))
    be = torch.exp(torch.empty(R).uniform_(0, math.log(n) ))
    G = torch.zeros(R, p + q, p + q)          # columns
    for i in range(p - 1):
        G[:, i, i] = c.sqrt(); G[:, i + 1, i] = c.sqrt() * r[:, i, 0]
    G[:, p - 1, p - 1] = x * be.sqrt(); G[:, p, p - 1] = be.sqrt()
    G = G + 1e-3 * torch.randn_like(G)
    y = torch.zeros(R, p); y[:, 0] = 1; y = y + 1e-3 * torch.randn_like(y)
    return [G, 1e-2 * torch.randn(R, q, q), y]
n = n0; st = chain_start(n)
f0 = F(*normalise(*st, n, p, k), n, p, k)[0]; print("raw best", f0.max().item())
it = IT
while n > 10:
    t0 = time.time(); bf, bp = optimise(k, n, p, q, R, it, start=st, lr=0.03)
    print(f"k={k} n={n} p={p} q={q}: " + " ".join(f"{v:.4f}" for v in bf[:4].tolist()), f"{time.time()-t0:.0f}s", flush=True)
    if bf[0] <= 0: break
    torch.save([v[:4] for v in bp], f"workspace/s29_scratch/cont_k{k}_n{n}_p{p}q{q}.pt")
    st = [v[:12].clone() for v in bp]; R = 12; it = IT // 2
    n = int(n / fac)
