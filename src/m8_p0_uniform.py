"""m = 8, pruned L9 basis P0: version of m7_uniform.py for the kernels of m8_p0_kernel.py.
Uniform-in-n fit: free kernel entries f_j(n) = n^{E_j} * sum_{i<=d} c_ji (n0/n)^i ; maximise the joint barrier on a grid in x=1/n.
usage: m8_p0_uniform.py L|U n0 deg ngrid out.pkl"""
import os, sys, time, pickle
NT = os.environ.get('NT', '4')
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS"): os.environ[v] = NT
import numpy as np, scipy.linalg as sl
from m8_p0_kernel import *
BL, EQ = load()
KEYS = sorted({('0' if not mk else '1', k) for _, mk, _, B, M in BL for R in M for d in R for k in d}, key=repr); KI = {k: i for i, k in enumerate(KEYS)}; NK = len(KEYS)
TOP = tuple(range(8))
def expo(z):
    return 0        # every kernel entry is O(1) as n -> oo
def rhs(w, side, n):
    if w == (): return Fr(1)
    if w == TOP: return Fr(1 if side == 'L' else -1)*Fr(n)**8/ff(Fr(n), 8)
    return Fr(0)
def param():
    """constant-coefficient elimination: pivot of each word equation = its most central k1 entry. returns free keys, dict pivot-> (w, coef, [(coef,key)])"""
    piv = {}
    for w, e in EQ.items():
        if w == (): z = ('0', ((), ()))
        else:
            c = [z for z in e if z[0] == '1']; z = min(c, key=lambda z: (-expo(z), abs(len(z[1][0])-len(z[1][1])), repr(z)))
        piv[z] = (w, e[z], [(q, y) for y, q in e.items() if y != z])
    free = [k for k in KEYS if k not in piv]; return free, piv
FREE, PIV = param()
CAP = {}
for z_, (w_, c_, o_) in PIV.items():
    if w_ != ():
        for q_, y_ in o_: CAP[y_] = min(CAP.get(y_, 99), expo(z_))
FI = {k: i for i, k in enumerate(FREE)}
def lin():
    """K = N f + (rhs part): N matrix NK x NF of small rationals, and list of (row, w, 1/coef)"""
    N = np.zeros((NK, len(FREE))); R = []
    for k in FREE: N[KI[k], FI[k]] = 1
    order = sorted(PIV, key=lambda z: (z[0] == '1', len(PIV[z][0])))
    for z in order:
        w, c, oth = PIV[z]; R.append((KI[z], w, 1/c))
        for q, y in oth: N[KI[z]] -= q/c*N[KI[y]]
    return N, R
NM, RM = lin()
# k0(0,0)=1 is a pivot itself: propagate its constant into the other equations
def K0vec(side, n):
    v = np.zeros(NK); v[KI[('0', ((), ()))]] = 1.0
    for z, (w, c, oth) in PIV.items():
        if w == (): continue
        r = float(rhs(w, side, n))
        for q, y in oth:
            if y == ('0', ((), ())): r -= q
        v[KI[z]] = r/c
    return v
def blocks_at(n):
    """list of (name, tensor k*k x NK as float) at n"""
    out = []; fn = float(n)
    for name, mk, mu, B, M in BL:
        k = len(B); T = np.zeros((k, k, NK)); t = '1' if mk else '0'
        for i in range(k):
            for j in range(k):
                for key, c in M[i][j].items(): T[i, j, KI[(t, key)]] = pev(c, fn)
        s = np.array([fn**(-(len(B[i][0]) and 0))*1.0 for i in range(k)]); out.append((name, T))
    return out
# ---- upper side: kernel at the scalar point: M_Ak0(n) y = 0 with y_q = n^{-|q|}; solved exactly over Q(n) for monomial-pivot variables
def upper_elim():
    import sympy as sp
    from sympy import QQ, ring, field
    Fd, X = field('x', QQ)                          # x = 1/n
    b = [x[0] for x in BL].index('Ak_0'); _, _, _, B, M = BL[b]; rows = []
    piv = {z: i for i, z in enumerate(PIV)}
    def poly(c):                                    # polynomial in n -> in x
        r = Fd(0)
        for i, a in enumerate(c): r += Fd(a)/X**i
        return r
    rh = Fd(-1)
    for j in range(1, 8): rh = rh/(1-j*X)           # upper: -(n^8)/(n)_8
    exact = {}
    def exp(z):                                     # key -> affine form in FREE
        if z in exact: return exact[z]
        if z in FI: r = {FI[z]: Fd(1)}
        else:
            w, c, oth = PIV[z]; r = {}
            cst = Fd(1) if w == () else (rh if w == TOP else Fd(0))
            r['c'] = cst/c
            for q, y in oth:
                for a, v in exp(y).items(): r[a] = r.get(a, Fd(0))-Fd(QQ(q, c))*v
        exact[z] = {a: v for a, v in r.items() if v != 0}; return exact[z]
    for i in range(len(B)):
        r = {}
        for j in range(len(B)):
            for key, c in M[i][j].items():
                q = poly(c)*X**len(B[j][0])
                for a, v in exp(('1', key)).items(): r[a] = r.get(a, Fd(0))+q*v
        fr = len(set(B[i][0])-{K})                 # the row is a sum over (n-1)...(n-fr) left words: divide by this number
        cn = Fd(1)
        for j in range(1, fr+1): cn = cn*(1-j*X)/X
        rows.append({a: v/cn for a, v in r.items() if v != 0})
    sub = {}
    def mono(v): 
        nu, de = v.numer, v.denom; return len(nu.terms()) == 1 and len(de.terms()) == 1
    def lenc(v): return len(v.numer.terms())+len(v.denom.terms())
    rows = [r for r in rows if r]
    vl = lambda v: min(m[0] for m, _ in v.numer.terms())-min(m[0] for m, _ in v.denom.terms())
    while rows:
        best = None
        for r in rows:                              # keep every row regular and nonzero at x = 0
            k = min(vl(v) for v in r.values())
            for a in r: r[a] = r[a]/X**k if k >= 0 else r[a]*X**(-k)
        for i, r in enumerate(rows):
            for a, v in r.items():
                if a == 'c' or vl(v) != 0: continue
                sc = (lenc(v), len(r), sum(a in q for q in rows)); best = min(best, (sc, i, a), key=lambda t: t[0]) if best else (sc, i, a)
        _, i, a = best; r = rows.pop(i); p = r.pop(a); e = {b_: -v/p for b_, v in r.items()}
        def rep(d):
            if a in d:
                c = d.pop(a)
                for b_, v in e.items():
                    d[b_] = d.get(b_, Fd(0))+c*v
                    if d[b_] == 0: del d[b_]
            return d
        rows = [q for q in (rep(q) for q in rows) if q]; 
        for q in rows:
            if set(q) == {'c'}: raise ValueError('inconsistent')
        for k in sub: sub[k] = rep(sub[k])
        sub[a] = e; print('  pivot', FREE[a], 'coef', p, flush=True) if os.environ.get('V') else None
    return sub
UF = r'D:\AutoMath\recht_re4\workspace\m8_p0_upper_elim.pkl'
def load_upper():
    """dict free-index -> {index or 'c': (num coeffs in x, den coeffs in x)}"""
    if os.path.exists(UF): return pickle.load(open(UF, 'rb'))
    s = upper_elim(); cv = lambda P: [(int(m[0]), str(c)) for m, c in P.terms()]
    out = {a: {b: (cv(v.numer), cv(v.denom)) for b, v in e.items()} for a, e in s.items()}; pickle.dump(out, open(UF, 'wb')); return out
class Prob:
    def __init__(S, side):
        S.side = side; S.sub = load_upper() if side == 'U' else {}; S.idx = [i for i in range(len(FREE)) if i not in S.sub]; S.E = np.array([min(expo(FREE[i]), CAP.get(FREE[i], 99)) for i in S.idx])
    def at(S, n):
        """list of (name, A0 (k,k), A (nf,k,k)) in scaled coordinates: f = n^E * g"""
        fn = float(n); v0 = K0vec(S.side, n); N = NM
        if S.sub:
            Z = np.zeros((len(FREE), len(S.idx))); z0 = np.zeros(len(FREE)); pos = {i: a for a, i in enumerate(S.idx)}
            for i in S.idx: Z[i, pos[i]] = 1
            ev = lambda P: sum(float(Fr(c))*fn**-m for m, c in P)
            for a, e in S.sub.items():
                for b, (nu, de) in e.items():
                    q = ev(nu)/ev(de)
                    if b == 'c': z0[a] = q
                    else: Z[a, pos[b]] = q
            v0 = v0+N@z0; N = N@Z
        N = N*fn**S.E[None, :].astype(float); out = []
        for name, T in blocks_at(n):
            if S.side == 'U' and name == 'Ak_0': T = T[1:, 1:]
            A = np.moveaxis(T@N, 2, 0); A0 = T@v0; s = np.sqrt(np.maximum(np.abs(A).max(0).diagonal(), np.abs(A0).diagonal())); A = A/s/s[:, None]; A0 = A0/s/s[:, None]; out.append((name, A0, A))
        return out
def barrier(P, Phi, c, R=None, T=50, verbose=True, target=None, final_center=True):
    """P: list over grid of block lists, Phi (ngrid, d+1). unknown c (nf, d+1). maximise mu: M_i(c) >= mu R_i, then analytic centre. """
    nf, q = c.shape; t0 = time.time()
    if R is None: R = [[np.eye(b[1].shape[0]) for b in g] for g in P]
    flat = [[b[2].reshape(nf, -1) for b in g] for g in P]
    def Ms(c): return [[b[1]+np.tensordot(phi@c.T, b[2], 1) for b in g] for g, phi in zip(P, Phi)]
    def mineig(M): return min(sl.eigh(m, r, eigvals_only=True, subset_by_index=[0, 0])[0] for g, h in zip(M, R) for m, r in zip(g, h))
    M = Ms(c); mu = mineig(M); mu -= 0.1*abs(mu)+0.1; nu = sum(b[1].shape[0] for g in P for b in g); tau = nu/1.0/max(1, abs(mu)); it = 0; cent = False
    def val(M, mu, tau):
        s = tau*mu
        for g, h in zip(M, R):
            for m, r in zip(g, h):
                try: L = np.linalg.cholesky(m-mu*r)
                except np.linalg.LinAlgError: return -np.inf
                s += 2*np.log(np.diag(L)).sum()
        return s
    while time.time()-t0 < T:
        it += 1; N = nf*q+(0 if cent else 1); H = np.zeros((N, N)); g_ = np.zeros(N); 
        for gi, (g, h, phi) in enumerate(zip(M, R, Phi)):
            HH = np.zeros((nf, nf)); gg = np.zeros(nf); hm = np.zeros(nf); hmm = 0; gm = 0
            for bi, (m, r) in enumerate(zip(g, h)):
                k = m.shape[0]; L = np.linalg.cholesky(m-mu*r); Li = sl.solve_triangular(L, np.eye(k), lower=True); W = np.matmul(np.matmul(Li, P[gi][bi][2]), Li.T).reshape(nf, -1); rr = (Li@r@Li.T).ravel()
                HH += W@W.T; e = np.eye(k).ravel(); gg += W@e; hm += W@rr; hmm += rr@rr; gm += rr@e
            pp = np.outer(phi, phi); H[:nf*q, :nf*q] += np.kron(HH, pp); g_[:nf*q] += np.kron(gg, phi)
            if not cent: H[-1, -1] += hmm; x = np.kron(hm, phi); H[-1, :-1] -= x; H[:-1, -1] -= x; g_[-1] -= gm
        if not cent: g_[-1] += tau
        dgh = np.sqrt(np.diag(H))+1e-300; Hs = H/dgh/dgh[:, None]; Hs[np.diag_indices(N)] += 1e-12; s = sl.solve(Hs, g_/dgh, assume_a='pos')/dgh; dec = float(g_@s); a = 1.0 if dec < 0.25 else 1/(1+dec**.5); 
        v0 = val(M, mu, 0 if cent else tau); al = 1.0
        while True:
            c2 = c+al*s[:nf*q].reshape(nf, q); mu2 = mu+(0 if cent else al*s[-1]); M2 = Ms(c2); v = val(M2, mu2, 0 if cent else tau)
            if v > v0+0.1*al*dec or al < 1e-6: break
            al *= .6
        if al == 1.0:
            while al < 60:
                c3 = c+1.7*al*s[:nf*q].reshape(nf, q); mu3 = mu+(0 if cent else 1.7*al*s[-1]); M3 = Ms(c3); v3 = val(M3, mu3, 0 if cent else tau)
                if v3 > v: al *= 1.7; c2, mu2, M2, v = c3, mu3, M3, v3
                else: break
        if al < 1e-6: break
        c, mu, M = c2, mu2, M2
        if verbose: print('   it %d mu %.5f tau %.1e dec %.2e al %.2f %s %.1fs' % (it, mu, tau, dec, al, 'C' if cent else '', time.time()-t0), flush=True)
        if cent:
            if dec < 1e-6: break
        elif dec < 1.0:
            if target is not None and mu > target and final_center: cent = True; mu = 0.0; continue
            if nu/tau < 1e-3*max(1e-2, abs(mu)): break
            tau *= 6
    return c, mu, M, mineig(M)
def grid(n0, m):
    x = (1-np.cos(np.pi*(np.arange(m)+.5)/m/1.0))/2; x = (x-x[0])/(x[-1]-x[0]); return [n0/max(v, 1e-6) for v in x][::-1]
if __name__ == '__main__':
    side, n0, d, m, out = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]; T0 = time.time(); S = Prob(side); nf = len(S.idx); ns = grid(n0, m); print(side, 'free', nf, 'grid', [round(v, 2) for v in ns], flush=True)
    Pn = [S.at(v) for v in ns]; print('setup %.1fs' % (time.time()-T0), flush=True)
    cen = []; Rs = []
    for v, g in zip(ns, Pn):
        c, mu, M, me = barrier([g], np.ones((1, 1)), np.zeros((nf, 1)), T=8, verbose=False, target=1e-7); cen.append(c[:, 0]); Rs.append(M[0]); print('n=%.3f mu=%.3e mineig %.3e max|g| %.2f' % (v, mu, me, abs(c).max()), flush=True)
    if d < 0: pickle.dump((ns, S.idx, cen), open(out, 'wb')); sys.exit()
    print('centres %.1fs' % (time.time()-T0), flush=True)
    Phi = np.array([[np.cos(i*np.arccos(np.clip(2*n0/v-1, -1, 1))) for i in range(d+1)] for v in ns])
    # weighted least squares start: weights = Hessian of the barrier at the centres
    nq = nf*(d+1); H = np.zeros((nq, nq)); r = np.zeros(nq)
    for g, R, phi, f in zip(Pn, Rs, Phi, cen):
        HH = np.zeros((nf, nf))
        for b, m in zip(g, R): Li = np.linalg.inv(np.linalg.cholesky(m)); W = (Li@b[2]@Li.T).reshape(nf, -1); HH += W@W.T
        H += np.kron(HH, np.outer(phi, phi)); r += np.kron(HH@f, phi)
    dg = np.sqrt(np.diag(H)); c0 = (sl.solve(H/dg/dg[:, None]+1e-11*np.eye(nq), r/dg, assume_a='pos')/dg).reshape(nf, d+1)
    c, mu, M, me = barrier(Pn, Phi, c0, R=Rs, T=float(os.environ.get('TL', '40')), target=float(os.environ.get('TARGET', '1e-3')))
    print('RESULT', side, 'n0', n0, 'deg', d, 'rel.mineig %.3e' % me, 'max|c| %.2e' % abs(c).max(), '%.1fs' % (time.time()-T0)); pickle.dump(dict(side=side, n0=n0, d=d, c=c, idx=S.idx, ns=ns, me=me), open(out, 'wb'))
