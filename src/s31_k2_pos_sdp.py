"""Uniform fit in the frame form: maximise t with a_(F,r) >= t for all blocks F and Bernstein controls r, subject to the word identity for all n (sampled at enough points).
 usage: n0 n1 d [spec]      spec: small (pruned words, default) | full | noP"""
import os, sys, time, pickle
for v in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'RAYON_NUM_THREADS'): os.environ[v] = os.environ.get('S31_THREADS', '6')
sys.path.insert(0, r'D:\AutoMath\recht_re4\workspace\pylibs'); sys.path.insert(0, r'D:\AutoMath\recht_re4\src')
import numpy as np, clarabel; from scipy import sparse
from s31_k2_pos_model import *
SCR = r'D:\AutoMath\recht_re4\workspace\s31_scratch'
W3 = [w for l in range(4) for w in rgs(l)]; A2 = [w for l in range(3) for w in rgs(l, 1)]; T1 = [(), (0,)]; P2 = [w for l in range(3) for w in rgs(l)]
SPEC = {'full': (dict(S0=W3, Ak=A2, T=T1, P=P2), ()), 'noP': (dict(S0=W3, Ak=A2, T=T1), ()),
 'small': (dict(S0=W3, Ak=[(), (0,), (1,), (0, 1), (1, 2)], T=T1, P=[(), (0,), (0, 1)]), {('Ak', (2,)), ('Ak', (1, 1)), ('P', (2,)), ('P', (1, 1))}),
 'mid': (dict(S0=W3, Ak=[(), (0,), (1,), (0, 1), (1, 2)], T=T1, P=[(), (0,), (0, 1)]), ()),
 'noPs': (dict(S0=W3, Ak=[(), (0,), (1,), (0, 1), (1, 2)], T=T1), {('Ak', (2,)), ('Ak', (1, 1))})}
def bern(n, n0, n1, d):
    if d == 0: return [1.]
    la = (1/n-1/n1)/(1/n0-1/n1); return [comb(d, r)*la**(d-r)*(1-la)**r for r in range(d+1)]
class Prob:
    def __init__(self, M, L, cn, scP=1):
        self.M = M; self.ws = wordlist(L); self.co = [M.coef(w, cn, scP) for w in self.ws]
        self.var = []; self.off = []
        for k, b in enumerate(M.blocks):
            s = 1 if b['ker'] else 0; m = len(b['F'])-s; self.off.append((len(self.var), m, s)); self.var += [(k, i+s, j+s) for j in range(m) for i in range(j+1)]
        self.ix = {v: i for i, v in enumerate(self.var)}; self.N = len(self.var)
    def rows(self, n):
        """matrix of the equations at the number n in the scaled unknowns m_ij = M_ij n^(l_i+l_j-EXP) (float), and the right-hand side"""
        R = np.zeros((len(self.ws), self.N)); b = np.zeros(len(self.ws)); n = float(n)
        for x, (w, co) in enumerate(zip(self.ws, self.co)):
            if len(set(w)) > n and n == int(n) and n < 6: continue          # patterns with more than n letters do not occur
            sc = n**(len(set(w))-2.); b[x] = pev(target(w), n)*sc
            for (k, i, j), p in co.items():
                g = pev(p, n)*sc; B = self.M.blocks[k]; l = B['l']; e = B['e']
                if g == 0: continue
                if not B['ker'] or i > 0: R[x, self.ix[k, i, j]] += g*n**(e-l[i]-l[j]); continue
                y = [pev(ffact(-B['h'], a), n) for a in B['fr']]; m = len(l)
                if j > 0:                                            # M_0j = - sum_i M_ij y_i
                    for q in range(1, m): R[x, self.ix[k, min(q, j), max(q, j)]] -= g*y[q]*n**(e-l[q]-l[j])
                else:
                    for q in range(1, m):
                        for r in range(q, m): R[x, self.ix[k, q, r]] += g*(1 if q == r else 2)*y[q]*y[r]*n**(e-l[q]-l[r])
        return R, b
    def solve(self, n0, n1, d, tol=1e-9, bound=None, ns=None, verbose=False, D=None, tl=600.):
        N = self.N; nv = N*(d+1)+1
        if ns is None: ns = [n0] if d == 0 and n0 == n1 else [1/((1/n0+1/n1)/2+(1/n0-1/n1)/2*np.cos(np.pi*(2*i+1)/24)) for i in range(12)]
        E = []; e = []
        for n in ns:
            R, b = self.rows(n); E.append(np.hstack([B*R for B in bern(n, n0, n1, d)])); e.append(b)
        E = np.vstack(E); e = np.concatenate(e); s = np.maximum(np.abs(E).max(1), 1e-300); E /= s[:, None]; e /= s
        U, S, Vt = np.linalg.svd(E, full_matrices=False); k = int((S > 1e-10*S[0]).sum()); Er = Vt[:k]; er = (U[:, :k].T@e)/S[:k]; self.rank = k; res = np.abs(E@(Er.T@er)-e).max(); self.res = res
        rows, cols, vals, rhs, cones = [], [], [], [], [clarabel.ZeroConeT(k)]; rhs = list(er); r = k; Es = sparse.coo_matrix(np.where(np.abs(Er) > 1e-14, Er, 0)); rows += list(Es.row); cols += list(Es.col); vals += list(Es.data)
        for c in range(d+1):
            for (o, m, st) in self.off:
                if not m: continue
                for j in range(m):
                    for i in range(j+1):
                        q = o+j*(j+1)//2+i; ro = r+j*(j+1)//2+i; rows.append(ro); cols.append(c*N+q); vals.append(-1. if i == j else -2**.5)
                        if i == j: rows.append(ro); cols.append(nv-1); vals.append(1.)
                r += m*(m+1)//2; rhs += [0.]*(m*(m+1)//2); cones.append(clarabel.PSDTriangleConeT(m))
        rows.append(r); cols.append(nv-1); vals.append(1.); rhs.append(1.); r += 1; cones.append(clarabel.NonnegativeConeT(1))
        q = np.zeros(nv); q[-1] = -1; st = clarabel.DefaultSettings(); st.verbose = verbose; st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol; st.max_iter = 200; st.time_limit = tl; st.max_threads = int(os.environ['OMP_NUM_THREADS'])
        o = clarabel.DefaultSolver(sparse.csc_matrix((nv, nv)), q, sparse.csc_matrix((vals, (rows, cols)), shape=(r, nv)), np.array(rhs), cones, st).solve(); x = np.array(o.x)
        return x[-1], x[:-1].reshape(d+1, N), str(o.status)
def cn37(k=17):
    """c(n) = (a+b n)/2^k >= sqrt((sqrt n+1)/2) on 2..37: a tangent at 37, returned as the polynomial 2^k c(n) n"""
    b = round(0.01092*2**k); a = next(a for a in range(int((1.88-37*.01092)*2**k), 10**9) if all(2*(a+b*n)**2 >= 4**k and (2*(a+b*n)**2-4**k)**2 >= n*16**k for n in range(2, 38))); return a, b
if __name__ == '__main__':
    n0, n1, d = map(int, sys.argv[1:4]); spec = sys.argv[4] if len(sys.argv) > 4 else 'small'; t0 = time.time(); w, dr = SPEC[spec]; M = Model({f: list(v) for f, v in w.items()}, set(dr)); a, b = cn37()
    P = Prob(M, 6, (0, a/2**17, b/2**17)); v = P.solve(n0, n1, d); print(n0, n1, d, spec, 'blocks', [m for _, m, _ in P.off], 'unknowns', P.N*(d+1), 'rank', P.rank, 'res %.1e' % P.res, 't=%.3e' % v[0], v[2], 'max|a| %.2e' % np.abs(v[1]).max(), '%.0fs' % (time.time()-t0), flush=True)
    pickle.dump(v, open(SCR+r'\u_%d_%d_%d_%s.pkl' % (n0, n1, d, spec), 'wb'))
