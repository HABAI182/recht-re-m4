"""Z_n-circulant probe for m=6: A_j = U^j V V* U^-j, V = d x r, U = diag(w^{f_k}), frequency list f (multiplicity allowed); W commutes with U.
Exact evaluation of W by subset DP, maximise -lambda_min(W)/||sum A/n||^6.  usage: n d r seconds seed | desa"""
import os, sys, time
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
from fractions import Fraction as Fr
from itertools import permutations
if sys.argv[1] == 'desa':   # fully exact, independent of the SDP code: explicit (n+1)x(n+1) rational matrices, self-adjoint and PSD for the form diag(1,c^2,..,c^2)
    for n in (6, 7, 8, 9):
        c2 = Fr(n, n-1); N = n+1; f = [[Fr(int(i == j))-Fr(1, n) for i in range(n)] for j in range(n)]
        A = [[[Fr(1)]+[c2*x for x in f[j]]]+[[f[j][i]]+[Fr(int(i == k)) for k in range(n)] for i in range(n)] for j in range(n)]
        D = [Fr(1)]+[c2]*n
        def psd(M):
            M = [r[:] for r in M]; m = len(M)
            for p in range(m):
                if M[p][p] < 0 or (M[p][p] == 0 and any(M[p][j] != 0 for j in range(p, m))): return False
                if M[p][p] == 0: continue
                for i in range(p+1, m):
                    q = M[i][p]/M[p][p]; M[i] = [x-q*y for x, y in zip(M[i], M[p])]
            return True
        for a in A:
            S = [[D[i]*a[i][j] for j in range(N)] for i in range(N)]; assert all(S[i][j] == S[j][i] for i in range(N) for j in range(N)) and psd(S)
        assert all(sum(a[i][j] for a in A) == (n if i == j else 0) for i in range(N) for j in range(N))
        dp = {0: [Fr(int(i == 0)) for i in range(N)]}     # W applied to u=e_0, by subsets
        for _ in range(6):
            nd = {}
            for s, v in dp.items():
                for j in range(n):
                    if not s >> j & 1:
                        w = [sum(x*y for x, y in zip(r, v) if y) for r in A[j]]; t = s | 1 << j; o = nd.get(t); nd[t] = w if o is None else [x+y for x, y in zip(o, w)]
            dp = nd
        W = [sum(v[i] for v in dp.values()) for i in range(N)]; den = 1
        for j in range(6): den *= n-j
        W = [x/den for x in W]; print('n', n, 'A_j PSD, sum A_j = nI exact; W u = lam u:', all(x == 0 for x in W[1:]), ' -lam =', -W[0], float(-W[0]), flush=True)
    sys.exit()
import torch; torch.set_num_threads(1)
n, d, r, T, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]); t0 = time.time(); g = torch.Generator().manual_seed(seed)
MASK = [[m for m in range(1 << n) if bin(m).count('1') == k] for k in range(7)]; POS = [{m: i for i, m in enumerate(l)} for l in MASK]
# by circulance fix i1=0 (first letter); n * sum over tuples starting at 0 is the U-average, so keep only the U-invariant part afterwards
den = 1
for j in range(6): den *= n-j
def Wm(A, full=False):
    B = A.shape[0]; dp = {1: A[:, 0]}
    prev = torch.stack([A[:, 0]], 1); pm = [1]
    for k in range(2, 7):
        nm = [m for m in MASK[k] if m & 1]; pos = {m: i for i, m in enumerate(nm)}; out = torch.zeros(B, len(nm), d, d, dtype=A.dtype)
        for i in range(1, n):
            src = [a for a, m in enumerate(pm) if not m >> i & 1]
            if src: out = out.index_add(1, torch.tensor([pos[pm[a] | 1 << i] for a in src]), prev[:, src]@A[:, i][:, None])
        prev, pm = out, nm
    return prev.sum(1)
best = (0, None); runs = 0
while time.time()-t0 < T:
    B = 24; runs += 1
    f = torch.stack([torch.cat([torch.randperm(n, generator=g) for _ in range((d+n-1)//n)])[:d] for _ in range(B)])
    ph = torch.exp(2j*np.pi*(f[:, None, :]*torch.arange(n)[None, :, None] % n)/n).to(torch.complex128); same = (f[:, :, None] == f[:, None, :])
    V = torch.complex(torch.randn(B, d, r, generator=g, dtype=torch.float64), torch.randn(B, d, r, generator=g, dtype=torch.float64)).requires_grad_(True); opt = torch.optim.Adam([V], lr=.05); nst = 250
    for st in range(nst):
        A0 = V@V.mH; S = torch.linalg.eigvalsh(A0*same)[:, -1]              # (1/n) sum_j A_j = U-invariant part of A_0
        X = A0/S[:, None, None]; A = ph[:, :, :, None]*X[:, None]*ph[:, :, None, :].conj(); w = Wm(A)*n/den*same; e = torch.linalg.eigvalsh((w+w.mH)/2)[:, 0]
        v, i = (-e).max(0)
        if v.item() > best[0]: best = (v.item(), (f[i].tolist(), V[i].detach().numpy().copy()))
        opt.zero_grad(); e.sum().backward(); opt.step()
        if time.time()-t0 > T: break
        if st == int(nst*.7):
            for q in opt.param_groups: q['lr'] = .01
print('circulant n', n, 'd', d, 'r', r, 'batches', runs, 'best R_- = %.7f' % best[0], 'freq', best[1][0], flush=True)
