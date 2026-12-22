"""Smooth search for m=7: maximise sign * e1^T W_7 e1 over A_i = C^-1 L_i L_i^* C^-*, C C^* = sum_{i=0}^n L_i L_i^* (A_0 = slack), so sum A_i <= I holds exactly.
S_7 e1 by subset recursion on vectors; L-BFGS.  The best point is re-evaluated independently as lambda_max(sign*W)/||sum A||^7 with full matrices.
usage: m7_smooth_probe.py n sign d r seconds seed desa|random real|complex"""
import os, sys, time, json
os.environ['OPENBLAS_NUM_THREADS'] = '1'; os.environ['OMP_NUM_THREADS'] = '1'
import numpy as np, torch
from itertools import combinations
from scipy.optimize import minimize
torch.set_num_threads(1); n, sg, d, r = map(int, sys.argv[1:5]); TL, seed, init, fld = float(sys.argv[5]), int(sys.argv[6]), sys.argv[7], sys.argv[8]
rng = np.random.default_rng(seed); cx = fld == 'complex'; dt = torch.complex128 if cx else torch.float64; M = 7
lev = []; prev = {(): 0}
for k in range(1, M+1):
    cur = {c: i for i, c in enumerate(combinations(range(n), k))}; P = np.array([[prev[tuple(x for x in c if x != i)] for i in c] for c in cur]); I = np.array([list(c) for c in cur]); rows = []
    for i in range(n): t, a = np.where(I == i); rows.append((torch.tensor(P[t, a]), torch.tensor(t)))
    lev.append((len(cur), rows)); prev = cur
f = 1.0
for j in range(M): f *= n/(n-j)
def value(L):
    G = torch.einsum('iab,icb->ac', L, L.conj()); C = torch.linalg.cholesky(G+1e-13*torch.eye(d, dtype=dt)); B = torch.linalg.solve_triangular(C, L, upper=False)
    v = torch.zeros(1, d, dtype=dt); v[0, 0] = 1
    for N, rows in lev:
        w = torch.zeros(N, d, dtype=dt)
        for i, (p, t) in enumerate(rows): w = w.index_add(0, t, (v[p]@B[i+1].conj())@B[i+1].T)
        v = w
    return sg*f*v.sum(0)[0].real, B
def pack(L): return np.concatenate([L.real.ravel(), L.imag.ravel()]) if cx else L.ravel()
def unpack(x): return torch.complex(x[:x.numel()//2], x[x.numel()//2:]).reshape(n+1, d, r) if cx else x.reshape(n+1, d, r)
def fun(x):
    if time.time()-t0 > TL: raise TimeoutError
    y = torch.tensor(x, requires_grad=True); v, _ = value(unpack(y)); (-v).backward(); val = float(v.detach())
    if val > best[0]: best[0] = val; best[1] = x.copy()
    cnt[0] += 1; return -val, y.grad.numpy().copy()
def check(x):
    with torch.no_grad(): _, B = value(unpack(torch.tensor(x)))
    A = [b@b.conj().T for b in B.numpy()][1:]; S = {(): np.eye(d)}
    for k in range(1, M+1): S = {c: sum(A[i]@S[tuple(y for y in c if y != i)] for i in c) for c in combinations(range(n), k)}
    W = sg*f*sum(S.values()); return float(np.linalg.eigvalsh((W+W.conj().T)/2)[-1]/np.linalg.eigvalsh(sum(A))[-1]**M)
def start(k):
    L = rng.normal(size=(n+1, d, r))+(1j*rng.normal(size=(n+1, d, r)) if cx else 0)
    if init == 'desa':
        z = (np.eye(n)-1/n)*np.sqrt(n/(n-1)); eps = [0.01, .05, .15, .3, .5][k % 5]; L = L*eps/np.sqrt(d); L[0] *= .1
        for j in range(n):
            m = np.eye(d); m[0, 1:n+1] += z[j]; m[1:n+1, 0] += z[j]; e, V = np.linalg.eigh(m[:, :]); o = np.argsort(-e)[:r]; Q = V[:, o]*np.sqrt(np.maximum(e[o], 0)); L[j+1, :, :len(o)] += Q
    else: L[0] *= rng.choice([.01, .3, 1])
    return L
best = [-9, None]; cnt = [0]; runs = []; t0 = time.time(); k = 0
try:
    while True:
        b0 = best[0]; res = minimize(fun, pack(start(k)), jac=True, method='L-BFGS-B', options=dict(maxiter=4000, maxfun=6000, maxcor=30, ftol=1e-13, gtol=1e-9)); runs.append(round(-res.fun, 6)); k += 1
except TimeoutError: pass
out = dict(n=n, side='upper' if sg > 0 else 'lower', d=d, r=r, field=fld, init=init, seed=seed, best=best[0], recheck=check(best[1]), finished_runs=len(runs), top=sorted(runs)[::-1][:4], evals=cnt[0])
print(json.dumps(out), flush=True); os.makedirs(r'D:\AutoMath\recht_re4\workspace\m7_probe', exist_ok=True); tag = '%d_%d_%d_%d_%s_%s_%d' % (n, sg, d, r, init, fld, seed)
json.dump(out, open(r'D:\AutoMath\recht_re4\workspace\m7_probe\%s.json' % tag, 'w')); np.save(r'D:\AutoMath\recht_re4\workspace\m7_probe\%s.npy' % tag, best[1])
