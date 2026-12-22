"""finite-eps explicit rational PSD counterexamples.  usage: n [N]
class 1 (b=1..m): A_b = sum_k w w^T, w = al_k phi + be_k 1 + ga_k e_b ; class 2: B = sum_k w w^T, w = al phi + be 1.  All vectors rational => PSD.  d=m+1.
Certificate: rational mu with mu I >= T (exact 2x2 minors + std scalar) and rational psi with <W>psi > (1-1/n) mu |psi|^2."""
import sys, json, math, time
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import minimize
import wv_k2_window_probe as wp, wv_k2_second_order as so, torch
W_ = r'D:\AutoMath\recht_re4\workspace\\'
def exact(m, N, C1, C2):
    """explicit d x d matrices; C1: list of (al,be,ga); C2: list (per class-2 matrix) of lists (al,be)"""
    n = m+N; d = m+1; D = 1
    for t in C1+[z for c in C2 for z in c]:
        for z in t: D = math.lcm(D, z.denominator)
    vec = lambda al, be, ga=0, b=None: np.array([int(al*D)]+[int(be*D)+(int(ga*D) if i == b else 0) for i in range(m)], dtype=object)
    fam = [np.array([vec(*t, b) for t in C1]) for b in range(m)]+[np.array([vec(*t) for t in c]) for c in C2]     # A = V^T V / D^2
    P = np.zeros((d, d), dtype=object); T = P.copy(); Q = P.copy()
    for V in fam: G = V.dot(V.T); P = P+V.T.dot(G).dot(V)
    for V in fam: G = V.dot(V.T); T = T+V.T.dot(V.dot(P).dot(V.T)).dot(V); G3 = G.dot(G).dot(G); Q = Q+V.T.dot(G3).dot(V)
    T1 = T[1:, 1:]; E = np.full((m, m), T1[0, 1], dtype=object); E[range(m), range(m)] = T1[0, 0]; ok = bool((T1 == E).all() and (T[0, 1:] == T[0, 1]).all() and (Q[0, 1:] == Q[0, 1]).all())
    F = lambda z: Fr(int(z), D**8); q11, q12, q22 = F(Q[0, 0]), F(Q[0, 1]), F(Q[1, 1]+(m-1)*Q[1, 2]); t11, t12, t22 = F(T[0, 0]), F(T[0, 1]), F(T[1, 1]+(m-1)*T[1, 2]); ts = F(T[1, 1]-T[1, 2])
    # basis phi, 1 (|1|^2=m): quadratic forms t11 a^2+2 m t12 ab+m t22 b^2
    f = np.array([[float(t11), float(t12)*m**.5], [float(t12)*m**.5, float(t22)]]); lam = max(np.linalg.eigvalsh(f)[-1], float(ts)); best = None
    for dg in (13, 15, 17, 19):
        mu = Fr(math.ceil(lam*(1+3e-16)*10**dg)+2, 10**dg) if dg < 16 else Fr(lam)*(1+Fr(1, 10**13))
        if mu >= ts and mu > t11 and (mu-t11)*(mu-t22)-m*t12**2 >= 0:
            w = np.linalg.eigh(f-np.array([[float(q11), float(q12)*m**.5], [float(q12)*m**.5, float(q22)]]))[1][:, -1]; r = Fr(w[1]/w[0]/m**.5).limit_denominator(10**9); val = ((t11-q11)+2*m*r*(t12-q12)+m*r*r*(t22-q22))/(1+m*r*r); e = val/mu-1+Fr(1, n)
            if best is None or e > best[0]: best = (e, mu, r)
    if best is None: return None
    return dict(n=n, d=d, m=m, N=N, class1=[[str(z) for z in t] for t in C1], class2=[[[str(z) for z in t] for t in c] for c in C2], mu=str(best[1]), psi='phi + (%s) 1' % best[2], structure_exact=ok, excess=float(best[0]), excess_positive_exact=best[0] > 0, REFUTES=bool(ok and best[0] > 0))
if __name__ == '__main__':
    n = int(sys.argv[1]); N = int(sys.argv[2]) if len(sys.argv) > 2 else 1; m = n-N; t0 = time.time(); y = np.array(json.load(open(W_+'logs\\s16_so_%d.json' % n))['best'][str(N)]['y']); Y = torch.tensor(y)
    # rebuild B at T_eta=T_phi and the best u
    B1, nu, B2 = so.build(Y, m, N); I = torch.eye(1); ph = lambda X0, x1: None
    def TWu(u, l, B1=B1, nu=nu, B2=B2):
        o = torch.ones(()); M = torch.cat([torch.cat([o.reshape(1, 1), u[:2].reshape(1, 2)], 1), torch.cat([u[:2].reshape(2, 1), l*B1+torch.outer(u[:2], u[:2])], 1)]); C = [(torch.stack([torch.stack([o, u[2+j]]), torch.stack([u[2+j], l*b+u[2+j]**2])]), l*s) for j, (b, s) in enumerate(B2)]; return M, l*nu, C
    def full(u, l): M, v, C = TWu(u, l); E = torch.eye(2); P = wp.phi(M, v, C, m, E, torch.ones(())); return wp.phi(M, v, C, m, *P)
    l = float((n*n/full(torch.zeros(2+N), 1.)[0][1, 1])**.25); best = None
    def excess(v):
        M, a, C = TWu(torch.tensor(v[:-1]), float(v[-1])*l); E = torch.eye(2); o = torch.ones(()); P = wp.phi(M, a, C, m, E, o); T = wp.phi(M, a, C, m, *P); Q = wp.phi(M@M, a*a, [(b@b, s*s) for b, s in C], m, E, o)
        return float(torch.linalg.eigvalsh(T[0]-Q[0])[-1]/max(float(torch.linalg.eigvalsh(T[0])[-1]), float(T[1]))-(1-1/n)), (M, a, C)
    cand = []
    for ep in (.003, .01, .03, .06, .1):
        for u1 in (0., .5, -.5):
            v0 = np.array([u1*ep/m, u1*ep/m]+[ep]*N+[1-ep*ep]); r = minimize(lambda v: -excess(v)[0]*1e9+1e3*max(0, .8*ep-abs(v[2]))/ep, v0, method='Nelder-Mead', options=dict(maxiter=1500, xatol=1e-13, fatol=1e-12, initial_simplex=np.array([v0]+[v0+np.eye(len(v0))[i]*(.2*ep if i < len(v0)-1 else .5*ep*ep) for i in range(len(v0))]))); e = excess(r.x)[0]; cand.append((e, ep, r.x))
    cand.sort(key=lambda t: -t[0]); print(n, 'N', N, 'best float excess %.3e at eps %.3f' % cand[0][:2], cand[0][2].round(6), flush=True); out = None
    for e, ep, v in cand[:3]:
        M, a, C = excess(v)[1]; ok = True
        L = np.linalg.cholesky(M.numpy()+1e-13*np.eye(3))
        # f_b = sqrt(m/(m-1)) (e_b - 1/m), eta = 1/sqrt m ; nu-part dropped (nu=%g)
        for den in (10**4, 10**6, 10**8, 10**10):
            R = lambda z: Fr(float(z)).limit_denominator(den); k = math.sqrt(m/(m-1)); C1 = [(R(L[0, i]), R(L[1, i]/m**.5-L[2, i]*k/m), R(L[2, i]*k)) for i in range(3)]; C2 = []
            for b, s in C: b = b.numpy(); K = np.linalg.cholesky(b+1e-13*np.eye(2)); C2.append([(R(K[0, i]), R(K[1, i]/m**.5)) for i in range(2)])
            r = exact(m, N, C1, C2)
            if r and (out is None or r['excess'] > out['excess']): out = r
            if r and r['REFUTES']: break
        if out and out['REFUTES']: break
    out and out.update(nu_dropped=float(nu)); json.dump(out, open(W_+'s16_k2_witness_n%d_N%d.json' % (n, N), 'w'), indent=1); print(json.dumps(out)[:1400], '%.0fs' % (time.time()-t0))
