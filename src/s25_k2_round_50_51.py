"""floating search and rounding: ordered-pairs witness for n; the exact check is s25_k2_verify_50_51.py.  usage: n"""
import sys, os, json, time
os.environ['OPENBLAS_NUM_THREADS'] = '1'
from fractions import Fraction as F
import numpy as np
from scipy.optimize import minimize
import s24_k2_uniform_pairs_alg as U
WS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'workspace'); n = int(sys.argv[1]); t0 = time.time()
old = json.load(open(WS+'/s23_k2_witness_n49.json')); z0 = np.array([float(F(x)) for x in old['g']+old['w']])
def ev(z, full=False):
    top = []; g, w = [float(x) for x in z[:3]], [float(x) for x in z[3:]]
    for Z in (U.TRIV, U.STD, U.S2, U.S11):
        G, T, Q = [np.array(x, float) for x in U.forms(*Z, n, g, w)]; L = np.linalg.inv(np.linalg.cholesky(G)); top.append(np.linalg.eigvalsh(L@T@L.T)[-1])
        if Z is U.TRIV: e, V = np.linalg.eigh(L@(T-Q)@L.T); v = L.T@V[:, -1]
    ex = e[-1]/max(top)-(1-1/n); return (ex, max(top), v[1]/v[0]) if full else ex
s = np.maximum(abs(z0), 1e-4); best = z0
for _ in range(6):
    r = minimize(lambda y: -ev(best+s*y)*1e6, np.zeros(10), method='Nelder-Mead', options=dict(maxfev=2500, xatol=1e-9, fatol=1e-7, adaptive=True, initial_simplex=np.vstack([np.zeros(10), .01*np.eye(10)]))); best = best+s*r.x; print(n, _, ev(best), '%.0fs' % (time.time()-t0), flush=True)
    if time.time()-t0 > 40: break
zr = [F(round(x*10**7), 10**7) for x in best]; ex, lam, r = ev([float(x) for x in zr], True); mu = F(int(lam*(1+ex/50)*10**7)+1, 10**7); psi = F(r).limit_denominator(3*10**6)
print('rounded excess', ex, 'mu', mu, 'psi', psi); assert ex > 0
json.dump(dict(k=2, n=n, d=1+n*(n-1), g=[str(x) for x in zr[:3]], w=[str(x) for x in zr[3:]], mu=str(mu), psi=str(psi), excess=float(ex), model=old['model']), open(WS+'/s25_k2_witness_n%d.json' % n, 'w'), indent=1)
