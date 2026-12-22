"""tau identical types H_t (+) N_t x I (multiplicity m_t) + one S_mo orbit (M,N) + two probes phi +- eps y. Continuous multiplicities.
usage: k p q tau IT n0 factor seed [restarts]"""
import sys
from s29_orbit import *

def unpack(P, n, p, k, integer=None):
    LH, LK, LM, LN, y, w = P
    H = LH @ T(LH); K = LK @ T(LK); M = LM @ T(LM); N = LN @ T(LN); y = y / y.norm(dim=-1, keepdim=True)
    fr = torch.softmax(w, -1) * (n - 2) if integer is None else integer      # last = orbit
    Xp, Xq, _ = Xs(H, K, M, N, fr, n, p, k)[k]
    t = torch.maximum(torch.linalg.eigvalsh(Xp)[..., -1], torch.linalg.eigvalsh(Xq)[..., -1])
    c = (t ** (-1 / (2 * k)))[..., None, None]
    return H * c[..., None], K * c[..., None], M * c, N * c, y, fr

def Xs(H, K, M, N, fr, n, p, k):
    b = M.shape[:-2]; q = N.shape[-1]; mo = fr[..., -1][..., None, None]; g = (fr[..., :-1] / n)[..., None, None]
    Xp = torch.eye(p).expand(*b, p, p); Xq = torch.eye(q).expand(*b, q, q); out = [(Xp, Xq, None)]
    for _ in range(k):
        Z = torch.zeros(*b, p + q, p + q); Z[..., :p, :p] = Xp; Z[..., p:, p:] = Xq
        W = M @ Z @ M
        Xp, Xq = W[..., :p, :p] * mo / n + (g * (H @ Xp[..., None, :, :] @ H)).sum(-3), \
                 (W[..., p:, p:] / (mo - 1) + (mo - 2) / (mo - 1) * (N @ Xq @ N)) * mo / n + (g * (K @ Xq[..., None, :, :] @ K)).sum(-3)
        out.append((Xp, Xq, None))
    return out

mv = lambda A, v: (A @ v[..., None])[..., 0]
def Fgen(H, K, M, N, y, fr, n, p, k):
    q = N.shape[-1]; tau = H.shape[-3]; b = y.shape[:-1]
    X = Xs(H, K, M, N, fr, n, p, k); mo = fr[..., -1]
    s = [torch.einsum('...i,...ij,...j', y, X[j][0], y) for j in range(k)]
    st = [(torch.ones(b), y, torch.zeros(*b, q), torch.zeros(*b, q, q), (0,) * (tau + 1))]
    s0 = [(y * y).sum(-1)]; m0 = [(y * y).sum(-1)]
    for j in range(k - 1):
        new = []; tot = n - 2 - j; S = 0.; MM = 0.
        for (pw, al, sg, Q, used) in st:
            for t in range(tau + 1):
                pr_ = pw * torch.clamp(fr[..., t] - used[t], min=0) / tot
                u2 = used[:t] + (used[t] + 1,) + used[t + 1:]
                if t < tau:
                    Kt = K[..., t, :, :]; al2 = mv(H[..., t, :, :], al); sg2 = mv(Kt, sg); Q2 = Kt @ Q @ Kt
                else:
                    pr = -sg / (mo - 1)[..., None]; om = mv(M, torch.cat([al, pr], -1)); xi = om[..., p:] - mv(N, pr)
                    al2 = om[..., :p]; sg2 = mv(N, sg) + xi; Q2 = N @ Q @ N + xi[..., :, None] * xi[..., None, :]
                S = S + pr_ * ((al2 * al2).sum(-1) + mo / (mo - 1) * Q2.diagonal(dim1=-1, dim2=-2).sum(-1) - (sg2 * sg2).sum(-1) / (mo - 1))
                MM = MM + pr_ * (al2 * y).sum(-1)
                if j < k - 2: new.append((pr_, al2, sg2, Q2, u2))
        st = new; s0.append(S); m0.append(MM)
    f = (n - k) * sum(s0) - (n - 1) * sum(s)
    for j in range(k):
        for i in range(j): f = f + s0[i] - 2 * m0[j - i - 1]
    return f, X[k]

def optimise2(P0, n, p, k, IT, lr=0.03):
    P = [v.clone().requires_grad_() for v in P0]
    opt = torch.optim.Adam(P, lr=lr); sch = torch.optim.lr_scheduler.CosineAnnealingLR(opt, IT, lr / 100)
    bf = torch.full((P[0].shape[0],), -1e18); bp = [v.detach().clone() for v in P]
    for it in range(IT):
        opt.zero_grad(); f, _ = Fgen(*unpack(P, n, p, k), n, p, k)
        g = f.detach().nan_to_num(-1e18); up = g > bf; bf = torch.where(up, g, bf)
        for a, v in zip(bp, P): a[up] = v.detach()[up]
        (-(torch.sign(f) * torch.log1p(f.abs())).nan_to_num(0)).sum().backward()
        for v in P: v.grad.nan_to_num_(0, 0, 0)
        opt.step(); sch.step()
    i = bf.argsort(descending=True)
    return bf[i], [v[i] for v in bp]

def start(R, n, p, q, tau):
    LH = 1e-2 * torch.randn(R, tau, p, p)
    for t in range(tau):
        for i in range(p - 1):
            # type t mostly carries hop t mod (p-1)
            on = 1. if i == t % max(p - 1, 1) else .05
            LH[:, t, i, i] += on * torch.empty(R).uniform_(.2, .8); LH[:, t, i + 1, i] += on * torch.empty(R).uniform_(.2, .8)
    x = torch.exp(torch.empty(R).uniform_(math.log(1 / n ** .5), 0)); be = torch.exp(torch.empty(R).uniform_(0, .6 * math.log(n)))
    LM = 1e-2 * torch.randn(R, p + q, p + q); LM[:, p - 1, 0] += x * be; LM[:, p, 0] += be
    y = 1e-2 * torch.randn(R, p); y[:, 0] = 1
    return [LH, 1e-2 * torch.randn(R, tau, q, q), LM, 1e-2 * torch.randn(R, q, q), y, torch.randn(R, tau + 1)]

if __name__ == "__main__":
    k, p, q, tau, IT, n0 = map(int, sys.argv[1:7]); fac = float(sys.argv[7]); seed = int(sys.argv[8]); R = int(sys.argv[9]) if len(sys.argv) > 9 else 192
    torch.manual_seed(seed); n = n0; P = start(R, n, p, q, tau); T0 = time.time(); it = IT
    while n > k + 6 and time.time() - T0 < 52:
        t0 = time.time(); bf, bp = optimise2(P, n, p, k, it)
        fr = torch.softmax(bp[5][0], -1) * (n - 2)
        print(f"k={k} n={n} p={p} q={q} tau={tau}: " + " ".join(f"{v:.4f}" for v in bf[:3].tolist()), "mult", [round(v, 1) for v in fr.tolist()], f"{time.time()-t0:.0f}s", flush=True)
        if bf[0] <= 0: break
        torch.save((n, [v[:4] for v in bp]), f"workspace/s29_scratch/ty_k{k}_p{p}q{q}t{tau}_s{seed}.pt")
        P = [v[:10].clone() for v in bp]; it = IT // 3; n = int(n / fac)
