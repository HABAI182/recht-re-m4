"""Second-order (near-scalar) test for k=2.  A_a = (1 + small) + B_a on R phi + (R eta + std S_m), coupling eps*u_a.
max over B with T_B <= n^2 of the top eigenvalue of the quadratic form
  F(u) = d^2/2 (W11 - c T11) + W12^2/(W11-W22) - c T12^2/(T11-T22)     (normalised by |u|^2, per n).
F>0 at some B  <=>  counterexamples arbitrarily close to that direct sum.  usage: n seconds"""
import os, sys, time, json
os.environ['OPENBLAS_NUM_THREADS'] = '1'; os.environ['OMP_NUM_THREADS'] = '1'
import numpy as np, torch
from scipy.optimize import minimize
from wv_k2_window_probe import phi
torch.set_num_threads(1); torch.set_default_dtype(torch.float64)
def build(y, m, N):
    l = torch.stack([torch.stack([y[0], y[0]*0]), torch.stack([y[1], y[2]])]); return l@l.T, y[3]**2, [(y[4+2*j]**2, y[5+2*j]**2) for j in range(N)]
def form(y, m, N):
    n = m+N; B1, nu, B2 = build(y, m, N); c = 1-1/n; I = torch.eye(2); o = torch.ones(())
    def TW(u):
        M = torch.cat([torch.cat([o.reshape(1, 1), u[:2].reshape(1, 2)], 1), torch.cat([u[:2].reshape(2, 1), B1], 1)]); C = [(torch.stack([torch.stack([o, u[2+j]]), torch.stack([u[2+j], b])]), s) for j, (b, s) in enumerate(B2)]
        P = phi(M, nu, C, m, I, o); T = phi(M, nu, C, m, *P); Q = phi(M@M, nu*nu, [(b@b, s*s) for b, s in C], m, I, o); return T, (T[0]-Q[0], T[1]-Q[1])
    u0 = torch.zeros(2+N, requires_grad=True); T, W = TW(u0); d = lambda f: torch.autograd.grad(f, u0, create_graph=True)[0]
    g = d(W[0][0, 0]-c*T[0][0, 0]); H = torch.stack([d(g[i]) for i in range(2+N)])/2; jw, jt = d(W[0][0, 1]), d(T[0][0, 1])
    Ts, Tst = T[0][1, 1]/n**2, T[1]/n**2; gw = W[0][0, 0]-W[0][1, 1]; gt = T[0][0, 0]-T[0][1, 1]
    sc = torch.diag(torch.tensor([m**-.5, m**-.5]+[1.]*N)); F = sc@(H+torch.outer(jw, jw)/gw-c*torch.outer(jt, jt)/gt)@sc/n
    z = torch.stack([m**.5*(1-B1[0, 0]), -m**.5*B1[0, 1]]+[1-b for b, _ in B2]); z = z/z.norm(); build.gauge = float((F@z).norm().detach())   # rotation of phi: exact null vector, deflated
    return F-10*torch.outer(z, z), Ts, Tst
def reduced(y, m, N):
    """scale B so that T_eta = T_phi, keep only u with T12(u)=0, deflate the gauge vector; returns top eigenvalue, T_std/T_phi"""
    n = m+N; B1, nu, B2 = build(y, m, N); I = torch.eye(1); o = torch.ones(())
    def TQ(u, B1, nu, B2):
        M = torch.cat([torch.cat([o.reshape(1, 1), u[:2].reshape(1, 2)], 1), torch.cat([u[:2].reshape(2, 1), B1], 1)]); C = [(torch.stack([torch.stack([o, u[2+j]]), torch.stack([u[2+j], b])]), s) for j, (b, s) in enumerate(B2)]; E = torch.eye(2)
        P = phi(M, nu, C, m, E, o); return phi(M, nu, C, m, *P), phi(M@M, nu*nu, [(b@b, s*s) for b, s in C], m, E, o)
    z0 = torch.zeros(2+N); T, _ = TQ(z0, B1, nu, B2); l = (n*n/T[0][1, 1])**.25; B1, nu, B2 = l*B1, l*nu, [(l*b, l*s) for b, s in B2]
    u0 = torch.zeros(2+N, requires_grad=True); T, Q = TQ(u0, B1, nu, B2); c = 1-1/n; d = lambda f: torch.autograd.grad(f, u0, create_graph=True)[0]
    g = d(c*0*T[0][0, 0]+T[0][0, 0]/n-Q[0][0, 0]); H = torch.stack([d(g[i]) for i in range(2+N)])/2; jq, jt = d(Q[0][0, 1]), d(T[0][0, 1]); gw = Q[0][1, 1]-Q[0][0, 0]
    S = torch.tensor([m**-.5, m**-.5]+[1.]*N); F = S[:, None]*(H+torch.outer(jq, jq)/gw)*S/n; jt = S*jt; jt = jt/jt.norm()
    z = torch.stack([m**.5*(1-B1[0, 0]), -m**.5*B1[0, 1]]+[1-b for b, _ in B2]); z = z/z.norm(); R = torch.eye(2+N)-torch.outer(jt, jt); reduced.res = (float((R@F@z).norm().detach()), float((jt@z).abs().detach())); F = R@F@R-10*torch.outer(z, z)-10*torch.outer(jt, jt)
    return torch.linalg.eigvalsh((F+F.T)/2)[-1], T[1]/n**2, gw/n
def run(n, N, rng):
    m = n-N; r = m**-.5*np.exp(.1*rng.normal()); s = (2*n/(m*r))**.5; M = s*np.array([[r, (r*(1-r))**.5], [(r*(1-r))**.5, 1-r]]); L = np.linalg.cholesky(M+1e-4*np.eye(2)); y0 = np.concatenate([[L[0, 0], L[1, 0], L[1, 1], .1], rng.choice([.05, .4])*np.abs(rng.normal(size=2*N))])
    if rng.random() < .3: y0 = y0*np.exp(.3*rng.normal(size=len(y0)))
    c = {}
    def ev(y):
        if c.get('k') != y.tobytes():
            Y = torch.tensor(y, requires_grad=True); f, a, w = reduced(Y, m, N); G = lambda v: torch.autograd.grad(v, Y, retain_graph=True)[0].numpy(); c.update(k=y.tobytes(), f=float(f.detach()), g=G(f), h=np.array([1-float(a.detach()), float(w.detach())-1e-3]), J=np.array([-G(a), G(w)]))
        return c
    q = minimize(lambda y: -ev(y)['f'], y0, jac=lambda y: -ev(y)['g'], method='SLSQP', constraints=[dict(type='ineq', fun=lambda y: ev(y)['h'], jac=lambda y: ev(y)['J'])], options=dict(maxiter=200, ftol=1e-12)); e = ev(q.x)
    return (e['f'], q.x.tolist()) if min(e['h']) > -1e-7 else (-9, None)
if __name__ == '__main__':
    n = int(sys.argv[1]); t0 = time.time(); rng = np.random.default_rng(n); best = {}; k = 0
    while time.time()-t0 < float(sys.argv[2]):
        N = 1+k % 4; k += 1
        try: f, y = run(n, N, rng)
        except Exception as ex: continue
        if f > best.get(N, (-9,))[0]: best[N] = (f, y)
    json.dump(dict(n=n, runs=k, best={a: dict(F=b[0], y=b[1]) for a, b in best.items()}), open(r'D:\AutoMath\recht_re4\workspace\logs\s16_so_%d.json' % n, 'w')); print(n, 'runs', k, 'gauge residuals', reduced.res, {a: '%.7f' % b[0] for a, b in sorted(best.items())}, flush=True)
