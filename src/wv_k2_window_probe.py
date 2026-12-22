"""k=2 window probe: S_m-equivariant primal optimiser.  n=m+N matrices on R^2 (trivial) + std(S_m):
class 1 = S_m-orbit A_b = M (3x3 PSD on phi,eta,f_b) + nu on the rest of std;  class 2 = N matrices (2x2 PSD) + scalar on std.
maximise W_phi,phi subject to T <= I;  excess = value-(1-1/n).    usage: wv_k2_window_probe.py n seconds [seed]"""
import os, sys, time, json
os.environ['OPENBLAS_NUM_THREADS'] = '1'; os.environ['OMP_NUM_THREADS'] = '1'
import numpy as np, torch
from scipy.optimize import minimize
torch.set_num_threads(1); torch.set_default_dtype(torch.float64)
def unpack(x, N):
    l = x[:6]; L = torch.stack([torch.stack([l[0], l[1]*0, l[1]*0]), torch.stack([l[1], l[2], l[1]*0]), torch.stack([l[3], l[4], l[5]])])
    B = []
    for j in range(N):
        a = x[7+4*j:11+4*j]; K = torch.stack([torch.stack([a[0], a[0]*0]), torch.stack([a[1], a[2]])]); B.append((K@K.T, a[3]**2))
    return L@L.T, x[6]**2, B
def phi(M, nu, B, m, X0, x1):
    Y = M@torch.block_diag(X0, x1.reshape(1, 1))@M; t = m*Y[:2, :2]; s = m*(Y[2, 2]+(m-2)*nu*nu*x1)/(m-1)
    for b, c in B: t = t+b@X0@b; s = s+c*c*x1
    return t, s
def TW(x, m, N):
    M, nu, B = unpack(x, N); I = torch.eye(2); o = torch.ones(()); P = phi(M, nu, B, m, I, o); T = phi(M, nu, B, m, *P)
    Q = phi(M@M, nu*nu, [(b@b, c*c) for b, c in B], m, I, o); return T, (T[0]-Q[0], T[1]-Q[1])
def cons(x, m, N):
    (t, s), W = TW(x, m, N); a, d, b = 1-t[0, 0], 1-t[1, 1], t[0, 1]; return torch.stack([-W[0][0, 0], a*d-b*b, a, d, 1-s])
def solve(x0, m, N, it=400):
    c = {}
    def ev(x):
        k = x.tobytes()
        if c.get('k') != k: X = torch.tensor(x, requires_grad=True); v = cons(X, m, N); c.update(k=k, v=v.detach().numpy(), J=np.array([torch.autograd.grad(v[i], X, retain_graph=True)[0].numpy() for i in range(5)]))
        return c
    r = minimize(lambda x: ev(x)['v'][0]*n_, x0, jac=lambda x: ev(x)['J'][0]*n_, method='SLSQP', constraints=[dict(type='ineq', fun=lambda x: ev(x)['v'][1:], jac=lambda x: ev(x)['J'][1:])], options=dict(maxiter=it, ftol=1e-15))
    return r.x
def value(x, m, N):                                # honest value: ratio of true lambda_max
    (t, s), (w, ws) = TW(torch.tensor(x), m, N); lt = max(float(torch.linalg.eigvalsh(t)[-1]), float(s)); return max(float(torch.linalg.eigvalsh(w)[-1]), float(ws))/lt
def start(m, N, rng, kind):
    n = m+N; e = lambda s: s*rng.normal()
    if kind == 0:                                   # Channel 16 family, perturbed
        x = m**-.5*np.exp(e(.3)); p = 2*n*np.exp(e(.05)); s = (p/(m*x))**.5; q = np.exp(rng.uniform(-9, -1)); v = np.array([0, x**.5, (1-x)**.5]); M = np.zeros((3, 3)); M[0, 0] = 1; M += s*np.outer(v, v)
        Bs = [np.outer(w, w) for w in ([(1-q)**.5, (-1)**j*q**.5] for j in range(N))]
    else:
        G = rng.normal(size=(3, 3))*np.exp(rng.normal(size=3)); M = G@G.T; M[0, 0] += 2; Bs = [(lambda g: g@g.T+np.diag([1, 0]))(rng.normal(size=(2, 2))) for _ in range(N)]
    f = n**-.5; L = np.linalg.cholesky(M*f+1e-9*np.eye(3)); x = [L[0, 0], L[1, 0], L[1, 1], L[2, 0], L[2, 1], L[2, 2], .01]
    for b in Bs: K = np.linalg.cholesky(b*f+1e-9*np.eye(2)); x += [K[0, 0], K[1, 0], K[1, 1], .01]
    x = np.array(x); (t, s), _ = TW(torch.tensor(x), m, N); return x/max(float(torch.linalg.eigvalsh(t)[-1]), float(s))**.25
if __name__ == '__main__':
    n_ = int(sys.argv[1]); TL = float(sys.argv[2]); rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 0); t0 = time.time(); best = {}; runs = 0
    while time.time()-t0 < TL:
        N = 1+runs % 4; kind = (runs//4) % 2; m = n_-N; runs += 1
        try: x = solve(start(m, N, rng, kind), m, N); v = value(x, m, N)-(1-1/n_)
        except Exception: continue
        if v == v and v > best.get(N, (-9,))[0]: best[N] = (v, x.tolist())
    json.dump(dict(n=n_, runs=runs, best={N: dict(excess=b[0], x=b[1]) for N, b in best.items()}), open(r'D:\AutoMath\recht_re4\workspace\logs\s16_probe_%d.json' % n_, 'w'))
    print(n_, 'runs', runs, 'excess by N:', {N: '%.3e' % b[0] for N, b in sorted(best.items())}, flush=True)
