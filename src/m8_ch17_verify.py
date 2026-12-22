"""Exact audit of Channel 17.  usage: sym | dense m n beta | q89 | thm | scan"""
import sys, json, time, itertools, math
from fractions import Fraction as Fr
import numpy as np
def rec(m, n, b, k2=None, mu2=None):
    b = Fr(b); k2 = (1+b*(n-2))/(n-1) if k2 is None else k2; mu2 = 2*n*(1-b)/((n-1)*(n-3)) if mu2 is None else mu2; c, s, t = Fr(1), Fr(0), Fr(0)
    for _ in range(m): c, s, t = c-k2*s, c+(1-2*b)*s-mu2*t, s+t
    return c
def mats(n, b, k, e, k2=None, e2=None):
    """on Q^n + Q^pairs.  k multiplies 1 z_i^T, e multiplies Pi E_i.  If k2,e2 are given the lower/upper couplings are (1,k2),(1,e2): a similar (non-symmetric) rational form of k=sqrt k2, e=sqrt e2"""
    pr = list(itertools.combinations(range(n), 2)); ix = {p: n+i for i, p in enumerate(pr)}; d = n+len(pr); Pi = {}
    for a, p in enumerate(pr):
        for c, q in enumerate(pr): z = len(set(p) & set(q)); Pi[a, c] = Fr(int(p == q))-Fr(z, n-2)+Fr(2, (n-1)*(n-2))      # projection onto S^(n-2,2)
    out = []
    for i in range(n):
        z = [Fr(int(j == i))-Fr(1, n) for j in range(n)]; A = np.full((d, d), Fr(0), dtype=object)
        for a in range(d): A[a, a] = Fr(1)
        up, lo = (k, k) if k2 is None else (k2, Fr(1)); eu, el = (e, e) if e2 is None else (e2, Fr(1))
        for a in range(n):
            for c in range(n): A[a, c] += -b*(Fr(int(a == c))-Fr(1, n))+b*n*z[a]*z[c]+up*z[c]+lo*z[a]
        for l in range(n):
            if l == i: continue
            col = ix[tuple(sorted((i, l)))]-n
            for a in range(len(pr)): A[n+a, l] += el*Pi[a, col]; A[l, n+a] += eu*Pi[a, col]
        out.append(A)
    return out, Pi
def Wu(A, m, n, v):
    D = 1
    for M in A:
        for z in M.flat: D = math.lcm(D, z.denominator)
    I = [np.array([[int(z*D) for z in r] for r in M], dtype=object) for M in A]; dp = {(): np.array([int(z) for z in v], dtype=object)}
    for l in range(m):
        nd = {}
        for S, x in dp.items():
            for i in range(n):
                if i not in S: t = tuple(sorted(S+(i,))); y = I[i].dot(x); nd[t] = nd[t]+y if t in nd else y
        dp = nd
    f = 1
    for i in range(m): f *= n-i
    return [Fr(int(z), D**m*f) for z in sum(dp.values())]
def ldl_psd(M):
    X = [list(r) for r in M]; d = len(X); rk = 0
    for p in range(d):
        h = X[p][p]
        if h < 0 or (h == 0 and any(X[p][p:])): return False, rk
        if h:
            rk += 1
            for i in range(p+1, d):
                if X[i][p]: f = X[i][p]/h; X[i] = [u-f*v if v else u for u, v in zip(X[i], X[p])]
    return True, rk
j = sys.argv[1]; t0 = time.time()
if j == 'sym':
    import sympy as sp
    n, b, k2, m2, x, th = sp.symbols('n beta k2 mu2 x theta'); N = sp.Matrix([[0, -k2, 0], [1, -2*b, -m2], [0, 1, 0]]); print('charpoly of (transfer - 1) = x(x^2+2 beta x+kappa^2+mu^2):', sp.expand((x*sp.eye(3)-N).det()-x*(x**2+2*b*x+k2+m2)) == 0)
    print('sat kappa^2+mu^2-2beta = (3-beta n)/(n-3):', sp.simplify((1+b*(n-2))/(n-1)+2*n*(1-b)/((n-1)*(n-3))-2*b-(3-b*n)/(n-3)) == 0)
    T = sp.eye(3)+N; v = sp.Matrix([1, 0, 0]); ok = True; bt = 1-sp.cos(th); M2 = 2*bt-k2; C = k2/(2*bt)/sp.cos(th/2)   # |lambda|=1: kappa^2+mu^2=2 beta
    for mm in range(0, 7):
        w = v
        for _ in range(mm): w = (T.subs({b: bt, m2: M2})*w)
        cl = 1+C*(sp.cos((2*mm-1)*th/2)-sp.cos(th/2)); ok &= all(abs(sp.N((w[0]-cl).subs({th: a, k2: c}), 30)) < 1e-20 for a in (sp.Rational(7, 10), sp.Rational(11, 10)) for c in (sp.Rational(1, 5), sp.Rational(1, 9)))
    print('closed form c_m = 1 + (kappa^2/(2 beta cos(theta/2))) (cos((m-1/2)theta)-cos(theta/2)), m=0..6 at 4 points, 30 digits:', ok)
elif j == 'dense':
    m, n, b = int(sys.argv[2]), int(sys.argv[3]), Fr(sys.argv[4]); k2 = (1+b*(n-2))/(n-1); e2 = (1-b)*(n-2)/Fr(n-3); A, Pi = mats(n, b, None, None, k2, e2)   # eps^2=(1-b)(n-2)/(n-1), e^2=eps^2 (n-1)/(n-3)
    S = sum(A); unital = all(S[a, c] == (n if a == c else 0) for a in range(len(S)) for c in range(len(S))); w = Wu(A, m, n, [1]*n+[0]*(len(S)-n)); c = w[0]; eig = all(z == c for z in w[:n]) and not any(w[n:]); mu2 = 2*n*e2/((n-1)*(n-2)); print(json.dumps(dict(m=m, n=n, beta=str(b), sum_is_nI=unital, u_is_eigenvector=eig, dense=str(c), recurrence=str(rec(m, n, b)), agree=c == rec(m, n, b), mu2_formula=mu2 == 2*n*(1-b)/((n-1)*(n-3)), value=float(c), dim_irrep=n*(n-1)//2, seconds=round(time.time()-t0, 1))))
elif j == 'q89':
    m, n = int(sys.argv[2]), int(sys.argv[3]); b = Fr(sys.argv[4]); f = lambda z: Fr(math.floor(math.sqrt(z)*120), 120); k = f((1+b*(n-2))/(n-1)); e = f((1-b)*(n-2)/Fr(n-3)); A, Pi = mats(n, b, k, e); S = sum(A); d = len(S)
    unital = all(S[a, c] == (n if a == c else 0) for a in range(d) for c in range(d)); sym = all((M == M.T).all() for M in A); psd = [ldl_psd(M) for M in A[:2]]; w = Wu(A, m, n, [1]*n+[0]*(d-n)); r = rec(m, n, b, k*k, 2*n*e*e/((n-1)*(n-2)))
    J = dict(m=m, n=n, space='Q^%d + Q^%d' % (n, d-n), beta=str(b), kappa=str(k), e=str(e), A_i='I - beta(I-J/n) + beta n z_i z_i^T + kappa(1 z_i^T+z_i 1^T) + e(Pi E_i + E_i^T Pi), E_i e_l = e_{il}', unital=unital, symmetric=sym, psd_exact=[p[0] for p in psd], eigenvector_u=all(z == w[0] for z in w[:n]) and not any(w[n:]), lambda_=str(w[0]), value=float(w[0]), matches_recurrence=w[0] == r, VIOLATES=w[0] > 1, seconds=round(time.time()-t0, 1)); print(json.dumps(J)); json.dump(J, open(r'D:\AutoMath\recht_re4\workspace\s16_m%d_n%d_upper_rational.json' % (m, n), 'w'), indent=1)
elif j == 'thm':
    import mpmath as mp; mp.mp.dps = 40
    for m in (5, 6, 7, 8, 9, 10, 12, 20):
        B = 3/(1-mp.cos(2*mp.pi/m)); bad = []; cnt = 0
        for n in range(m, int(mp.ceil(B-mp.mpf(10)**-30))):
            cnt += 1; hi = min(2*mp.pi/(m-1), mp.acos(1-mp.mpf(3)/n)); th = (2*mp.pi/m+hi)/2; b = Fr(str(mp.nstr(1-mp.cos(th), 14))); sk = (1+b*(n-2))/(n-1); sm = 2*n*(1-b)/((n-1)*(n-3)); f = 2*b/(sk+sm); c = rec(m, n, b, f*sk, f*sm)
            if not (0 < b < 1 and f <= 1 and c > 1): bad.append((n, float(b), float(f), float(c)))
        print('m', m, 'bound 3/(1-cos)=%s' % mp.nstr(B, 10), 'ceil', int(mp.ceil(B-mp.mpf(10)**-30)), 'integers n in [m,bound):', cnt, 'exact rational failures of W<=I at all of them:', not bad, bad[:2], '3m^2/(2pi^2)=%.3f' % float(3*m*m/(2*mp.pi**2)), flush=True)
elif j == 'scan':
    for m, n, s in ((8, 9, 1), (8, 10, 1), (8, 11, 1), (8, 12, 1), (5, 5, 1), (6, 7, 1), (7, 9, 1), (8, 11, -1), (8, 14, -1)):
        g = max(((s*float(rec(m, n, Fr(i, 400), None if s > 0 or i >= 0 else 0, None if z else Fr(0))), i/400, 'S2' if z else 'no S2') for i in range(0, 401) for z in (0, 1))); print(m, n, 'max of %+d*c_m over beta grid:' % s, g)
    print('Zhong (8,14) beta=1/17:', float(rec(8, 14, Fr(1, 17), None, Fr(0)))); print({k: str(rec(*k[:2], Fr(k[2]))) for k in ((6, 6, '1/5'), (7, 7, '1/5'), (7, 8, '1/5'), (8, 8, '1/5'), (8, 9, '0'), (8, 9, '1/5'), (8, 10, '1/5'))})
