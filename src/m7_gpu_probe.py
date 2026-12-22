"""GPU probe for m=7: ratio R = lambda_max(sign * W_7), W_7 = n^7/(n)_7 S_7(A) / ||sum A||^7  (R > 1 is a violation).
usage: m7_gpu_probe.py n sign d r seconds batch init        init: random | desa | fano | ring | octa   (seeds are evaluated first, then used as Adam starts)"""
import os, sys, time, json
os.environ['OPENBLAS_NUM_THREADS'] = '1'
import numpy as np, torch
from itertools import combinations
n, sg, d, r, TL, B, init = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
dev = 'cuda'; dt = torch.complex128; M = 7; torch.manual_seed(7); rng = np.random.default_rng(7)
lev = []; prev = {(): 0}
for k in range(1, M+1):
    cur = {c: i for i, c in enumerate(combinations(range(n), k))}
    lev.append((torch.tensor([[i for i in c] for c in cur], device=dev), torch.tensor([[prev[tuple(x for x in c if x != i)] for i in c] for c in cur], device=dev))); prev = cur
f = 1.0
for j in range(M): f *= n/(n-j)
def W7(A):                                   # A: (b,n,d,d)
    S = torch.eye(A.shape[-1], dtype=dt, device=dev).expand(A.shape[0], 1, -1, -1)
    for I, Pv in lev: S = sum(A[:, I[:, a]]@S[:, Pv[:, a]] for a in range(I.shape[1]))
    return f*S.sum(1)
def ratio(A):
    W = W7(A); W = (W+W.mH)/2; return torch.linalg.eigvalsh(sg*W)[:, -1]/torch.linalg.eigvalsh(A.sum(1))[:, -1]**M
def T(x): return torch.tensor(np.asarray(x), dtype=dt, device=dev)
def desa(n):
    z = (np.eye(n)-1/n)*np.sqrt(n/(n-1)); out = []
    for j in range(n): m = np.eye(n+1); m[0, 1:] += z[j]; m[1:, 0] += z[j]; out.append(m)
    return np.array(out)
S1 = np.zeros((3, 3, 3), complex)
for a, b, c in ((0, 1, 2), (1, 2, 0), (2, 0, 1)): S1[c, a, b] = -1j; S1[c, b, a] = 1j
def spin(u, a, b): h = np.einsum('i,iab->ab', u, S1); return np.eye(3)+a*h+b*(h@h-2*np.eye(3)/3)
def scan(pts):                               # A = I + a (u.S) + b ((u.S)^2 - 2/3), PSD part of the (a,b) plane
    best = (-9,)
    g = [(a, b) for a in np.linspace(0, 1.5, 61) for b in np.linspace(-1.5, 3, 91) if 1-2*b/3 >= -1e-12 and 1+b/3-a >= -1e-12]
    X = T([[spin(u, a, b) for u in pts] for a, b in g]); q = ratio(X); i = int(q.argmax()); return float(q[i]), g[i], X[i]
seeds = []; info = {}
if init == 'desa': seeds = [T(desa(n))]
if init == 'fano':
    w = np.exp(2j*np.pi/7)
    for F in ((0, 1, 3), (2, 4, 5, 6)):
        v = np.array([[w**(x*j) for x in F] for j in range(7)]); P = np.einsum('ia,ib->iab', v, v.conj()); th = np.linspace(0, 1, 101); X = T([(1-t)*P+t*np.eye(len(F)) for t in th]); q = ratio(X); i = int(q.argmax()); info['fano%d' % len(F)] = dict(rank1=float(q[0]), best_mix=[float(q[i]), float(th[i])])
        if len(F) == d: seeds.append(X[i])
if init == 'ring':                           # triangle z=2/3 + square z=-1/2, relative twist
    best = None
    for tw in np.linspace(0, np.pi/6, 4):
        pts = [(np.sqrt(5)/3*np.cos(t), np.sqrt(5)/3*np.sin(t), 2/3) for t in 2*np.pi*np.arange(3)/3]+[(np.sqrt(3)/2*np.cos(t+tw), np.sqrt(3)/2*np.sin(t+tw), -.5) for t in np.pi*np.arange(4)/2]
        s = scan(np.array(pts)); best = s if best is None or s[0] > best[0] else best
    info['spin1_2design'] = [best[0], [float(x) for x in best[1]]]; seeds = [best[2]]
if init == 'octa':                           # spin-1 octahedron + multiples of I
    O = np.vstack([np.eye(3), -np.eye(3)]); th = np.linspace(0, 1.5, 301); X = T([[(n-(n-6)*e)/6*spin(u, 1.5, 1.5) for u in O]+[e*np.eye(3)]*(n-6) for e in th]); q = ratio(X); i = int(q.argmax()); info['octa_pad'] = [float(q[i]), float(th[i])]; seeds = [X[i]]
seedval = [float(ratio(s[None])[0]) for s in seeds]
def root(A): e, V = torch.linalg.eigh(A); return V*e.clamp(min=0).sqrt()[..., None, :]
X = torch.randn(B, n, d, r, dtype=dt, device=dev)
if init == 'desa' and d >= n+1 or init in ('fano', 'ring', 'octa') and seeds:
    s = root(seeds[0]); k = s.shape[-1]; Y = torch.zeros(B, n, d, r, dtype=dt, device=dev); Y[:, :, :k, :min(k, r)] = s[..., -min(k, r):]; eps = torch.logspace(-3, -.3, B, dtype=torch.float64, device=dev)[:, None, None, None]; X = Y+eps*torch.randn_like(Y)
X.requires_grad_(True); opt = torch.optim.Adam([X], lr=.03); t0 = time.time(); best = -9; it = 0; hist = []
while time.time()-t0 < TL:
    for q in opt.param_groups: q['lr'] = .03*(1-(time.time()-t0)/TL)+3e-4
    R = ratio(X@X.mH); opt.zero_grad(); (-R.sum()).backward(); opt.step(); it += 1; best = max(best, float(R.detach().max()))
    with torch.no_grad(): X /= torch.linalg.eigvalsh((X@X.mH).sum(1))[:, -1].sqrt()[:, None, None, None]/n**.5
    if it % 50 == 0: hist.append(round(float(R.detach().max()), 6))
out = dict(n=n, side='upper' if sg > 0 else 'lower', d=d, r=r, init=init, seeds=info, seed_ratio=seedval, best=best, top=[round(float(x), 6) for x in R.sort(descending=True)[0][:4]], iters=it, late_gain=(hist[-1]-hist[-len(hist)//4-1]) if len(hist) > 4 else None)
print(json.dumps(out), flush=True); open(r'D:\AutoMath\recht_re4\workspace\m7_gpu_probe.jsonl', 'a').write(json.dumps(out)+'\n')
