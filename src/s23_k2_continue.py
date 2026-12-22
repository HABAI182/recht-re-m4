"""follow the negative branch of the face form from n = 45 to other n, in enlarged multiplicities.  usage: start.pt seconds noise seed n_list(comma) m0 m1 m2 m11 [m3 m21 m111]
Runs whose W_0 top exceeds 0.97 (n^2-n) are discarded (B nearly extremal itself, resolvents singular)."""
import sys, time, torch
from s23_k2_symmetrised import *
torch.set_num_threads(1); f, sec, noise, seed = sys.argv[1], float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]); ns = list(map(int, sys.argv[5].split(','))); mult = tuple(map(int, sys.argv[6:])); torch.manual_seed(seed)
n0, m_old, y_old = torch.load(f)
def embed(n, m_old, y_old, mult):
    a, b = Prob(n, m_old), Prob(n, mult); out = []; o = 0; blk = {}
    for (mu, _, idx), k in zip(a.mus, a.sz):
        w, V = torch.linalg.eigh(y_old[0, o:o+k*k].reshape(k, k)@y_old[0, o:o+k*k].reshape(k, k).T); L = V@torch.diag(w.clamp_min(0).sqrt())@V.T; o += k*k; pos = []; c = 0
        for i in idx: pos += [(a.lams[i][0], j) for j in range(a.lams[i][1])]
        blk[mu] = (L, pos)
    for (mu, _, idx), k in zip(b.mus, b.sz):
        L = torch.zeros(k, k); pos = [(b.lams[i][0], j) for i in idx for j in range(b.lams[i][1])]
        if mu in blk:
            L0, p0 = blk[mu]; ix = [pos.index(q) if q in pos else None for q in p0]
            for s, u in enumerate(ix):
                for t, v in enumerate(ix):
                    if u is not None and v is not None: L[u, v] = L0[s, t]
        out.append(L.reshape(-1))
    return torch.cat(out)[None]
y = embed(n0, m_old, y_old, mult); t0 = time.time(); best = {}
for n in ns:
    p = Prob(n, mult); t1 = time.time(); b = None; k = 0
    while time.time()-t1 < sec/len(ns):
        y0 = y+(noise if k else 1e-3)*torch.randn_like(y)*float(y.abs().max())
        try: v, z, r = optimise(p, 'face', y0, 80, (32, 200, 2000))
        except Exception: k += 1; continue
        k += 1; w = float(torch.linalg.eigvalsh(r[4])[0, -1])/(n*n-n)
        if w < .97 and v == v and (b is None or v < b[0]): b = (v, z, [round(float(torch.linalg.eigvalsh(q)[0, -1])/n, 3) for q in r[2]], w)
    if b is None: print(n, 'none'); break
    y = b[1]; best[n] = b; torch.save((n, mult, y), r'D:\AutoMath\recht_re4\workspace\scratch\s23\cont_%d_%s_%d.pt' % (n, ''.join(map(str, mult)), seed))
print('mult', mult, 'noise', noise, 'seed', seed, {n: ('%.3e' % b[0], b[2], round(b[3], 2)) for n, b in best.items()}, '%.0fs' % (time.time()-t0), flush=True)
