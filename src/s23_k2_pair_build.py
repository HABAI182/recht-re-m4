"""build s23_k2_witness_n{n}.json from the face solution cont_{n}_1211_{seed}.pt: explicit vectors on pairs, finite eps, rounding.  usage: n file"""
import sys, json, math, time, torch, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import minimize
from s23_k2_symmetrised import Prob
torch.set_num_threads(1); n = int(sys.argv[1]); _, mult, y = torch.load(sys.argv[2]); assert mult == (1, 2, 1, 1); p = Prob(n, mult); mu, M, P, T, W0 = p.face(y); big = Prob(n, (2, 2, 1, 1)); r2 = math.sqrt
# orthonormal model: triv 1/sqrt(n(n-1)); std f -> (f(p)+f(q))/sqrt(2(n-2)), (f(p)-f(q))/sqrt(2n); sym and antisym zero-marginal parts
N1, N2 = r2(2*(n-2)), r2(2*n)
def names(): return ['ac', 'ca', 'ax', 'xa', 'cx', 'xc', 'xx']
ev = np.zeros((7, 8))        # values of the 8 basis functions at the 7 pair types; columns 0..2: triv, std1, std2 of the S_{n-1}-fixed vector; 3..6: std1, std2, sym, anti for f = delta_c - 1/(n-1)
fa = lambda z: ({'a': 1.}.get(z, 0.)-1/n)/r2(1-1/n); fc = lambda z: 0. if z == 'a' else (1. if z == 'c' else 0.)-1/(n-1)
S2 = r2(2*(1+1/(n-3)**2*(n-3))); 
def sym(p_, q_): return fc(q_) if p_ == 'a' else fc(p_) if q_ == 'a' else -(fc(p_)+fc(q_))/(n-3)
def anti(p_, q_): return fc(q_) if p_ == 'a' else -fc(p_) if q_ == 'a' else (fc(p_)-fc(q_))/(n-1)
cnt = [1, 1, n-2, n-2, n-2, n-2, (n-2)*(n-3)]
for i, t in enumerate(names()): a, b = t; ev[i, :7] = [1/r2(n*(n-1)), (fa(a)+fa(b))/N1, (fa(a)-fa(b))/N2, (fc(a)+fc(b))/N1, (fc(a)-fc(b))/N2, sym(a, b), anti(a, b)]
nf = 1-1/(n-1)
for j in (5, 6): ev[:, j] *= r2(nf/sum(c*v*v for c, v in zip(cnt, ev[:, j])))
assert all(abs(sum(c*v*v for c, v in zip(cnt, ev[:, j]))-(1 if j < 3 else nf)) < 1e-10 for j in range(7))
M0 = M[p.mu0][0]; j1 = next(j for j, (m, _, _) in enumerate(p.mus) if m == (n-2, 1)); assert [p.lams[i][0] for i in p.mus[j1][2]] == [(1,), (2,), (1, 1)]
top = lambda K: (lambda e: (float(e[0][-1]), (e[1][:, -1]*e[0][-1].sqrt()).numpy(), float(e[0][-2])))(torch.linalg.eigh(K)); b0, v0, r0 = top(M0); b1, v1, r1 = top(M[j1][0]); print('rank-one checks', b0, r0, b1, r1)
# minimiser x of the face form
from s23_k2_symmetrised import torch as _t
def xmin():
    q = 1; K = 3; I = torch.eye(K); M0_ = M[p.mu0]; Pr = p.restrict(P, p.mu0); C = n*M0_[:, :q, :q]; H = n*I+n*(I+M0_)@(I+M0_); S = I[:q].expand(1, q, K); Y = (I+M0_)[:, :q]; Z = n*n*S+n*C@Y+n*(M0_@Pr)[:, :q]; W = Z-n*(I+M0_+M0_@M0_+M0_@M0_@M0_)[:, :q]
    G = (n*(H-Pr)-n*n*(S.mT@Y+Y.mT@S)+(n-1)*Z.mT@torch.linalg.inv(n*n*(1+1e-9)*torch.eye(q)-T[0])@Z-n*W.mT@torch.linalg.inv((n*n-n)*torch.eye(q)-W0)@W)[0]/n; L = torch.linalg.cholesky(H[0]); Li = torch.linalg.inv(L); g = torch.linalg.qr(L.T@(I-M0_[0])[:, :q])[0]; w, V = torch.linalg.eigh(Li@G@Li.T+2*g@g.T); x = Li.T@V[:, 0]; return (x/x.norm()).numpy()
x0 = xmin()
def blocks(z):
    """z = x(3), v0(3), v1(4): A_a as reduced matrices"""
    x, a, b = z[:3], z[3:6], z[6:10]; g = np.concatenate([[1.], x]); v = np.concatenate([[0.], a]); K0 = np.outer(g, g)+np.outer(v, v); K1 = np.outer(b, b); out = []
    for (m, _, idx), k in zip(big.mus, big.sz): out.append(torch.tensor(K0 if m == (n-1,) else K1 if m == (n-2, 1) else np.zeros((k, k)))[None])
    return out
def ex(z):
    P, T, Q = big.PTQ(blocks(z)); t = [torch.linalg.eigvalsh(k)[0] for k in T]; return float(torch.linalg.eigvalsh(T[0]-Q[0])[0, -1]), float(t[0][-1]), max(float(k[-1]) for k in t[1:])
def excess(z): w, a, b = ex(z); return w/max(a, b)-(1-1/n)
def adj(z):
    """rescale B so that the other sectors of T stay just below the trivial top"""
    z = z.copy()
    for _ in range(4): w, a, b = ex(z); z[3:] *= (a*(1-1e-9)/b)**.25
    return z
best = None
for e in np.exp(np.linspace(math.log(3e-3), math.log(.2), 25)):
    z = adj(np.concatenate([e*x0, v0, v1])); v = excess(z)
    if best is None or v > best[0]: best = (v, e, z)
print('n', n, 'start excess %.3e at eps %.4f' % best[:2]); sc = np.maximum(np.abs(best[2]), .02)
f = lambda u: -excess(adj(best[2]+u*sc))*1e9; o = minimize(f, np.zeros(10), method='BFGS', options=dict(maxiter=60, eps=1e-6)); z = adj(best[2]+o.x*sc); print('optimised excess %.3e' % excess(z))
wv = np.array([ev[i, :3]@z[3:6]/r2(n-1)+ev[i, 3:7]@z[6:10] for i in range(7)]); gv = np.array([ev[2, :3]@z[:3], ev[3, :3]@z[:3], ev[6, :3]@z[:3]])
def reduce_(g, w):
    A = lambda V: np.linalg.lstsq(ev[:, :7], V, rcond=None)[0]; G = np.array([[1/r2(n*(n-1)), ev[2, 1], ev[2, 2]], [1/r2(n*(n-1)), ev[3, 1], ev[3, 2]], [1/r2(n*(n-1)), ev[6, 1], ev[6, 2]]]); x = np.linalg.solve(G, g); c = A(w); return np.concatenate([x, c[:3]*r2(n-1), c[3:7]])
for dg in range(3, 13):
    gr = [Fr(round(v*10**dg), 10**dg) for v in gv]; wr = [Fr(round(v*10**dg), 10**dg) for v in wv]; zz = reduce_(np.array([float(v) for v in gr]), np.array([float(v) for v in wr]))
    if excess(zz) > .5*excess(z): break
w_, a, b = ex(zz); P_, T_, Q_ = big.PTQ(blocks(zz)); vec = torch.linalg.eigh(T_[0]-Q_[0])[1][0, :, -1]; r = Fr(float(vec[1]/vec[0])/r2(n*(n-1))).limit_denominator(10**7); m = max(a, b); q = 12-int(math.floor(math.log10(m))); m = Fr(math.ceil(m*(1+2e-13)*10**q)+1, 10**q)
json.dump(dict(k=2, n=n, d=1+n*(n-1), g=[str(v) for v in gr], w=[str(v) for v in wr], mu=str(m), psi=str(r), excess=float(excess(zz)), model='V = R phi + R^{ordered pairs}; A_a = g_a g_a^T + sum_c w_ac w_ac^T; see src/s23_k2_pair_verify.py'), open(r'D:\AutoMath\recht_re4\workspace\s23_k2_witness_n%d.json' % n, 'w'), indent=1)
print('digits', dg, 'g', [str(v) for v in gr], 'w', [str(v) for v in wr], 'excess %.3e' % excess(zz), flush=True)
