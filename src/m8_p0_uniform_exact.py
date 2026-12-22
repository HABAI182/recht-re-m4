"""Exact uniform certificate. m = 8, basis P0. usage: m8_p0_uniform_exact.py fit.pkl BITS maxsub [out.json]
free entries rounded to multiples of 2^-BITS (coefficients in powers of x=1/n); all other entries by the exact word equations (and, for U, the exact kernel condition).
PSD on x in [0,1/n0]: Mhat(x)*q(x), q>0, is a polynomial matrix; its Bernstein coefficient matrices on each subinterval are shown PD by exact LDL^T."""
import sys, json, time, pickle
from math import comb, lcm
from m8_p0_uniform import *
def pa(a, b): m = max(len(a), len(b)); return [(a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0) for i in range(m)]
def pm(a, b):
    r = [Fr(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i+j] += x*y
    return r
def divlin(p, j):
    """exact division of p by (1-jx) or None"""
    q = []; c = Fr(0)
    for a in p: c = a+j*c; q.append(c)
    return q[:-1] if q[-1] == 0 else None
def factor_den(de):
    """den polynomial (list of (deg,coef str)) = const * prod (1-jx)^e ; returns const, exps"""
    d = max(m for m, _ in de); p = [Fr(0)]*(d+1)
    for m, c in de: p[m] = Fr(c)
    ex = [0]*8
    for j in range(1, 8):
        while len(p) > 1:
            q = divlin(p, j)
            if q is None: break
            p = q; ex[j] += 1
    assert len(p) == 1, 'unexpected denominator'; return p[0], ex
def lin(ex):
    r = [Fr(1)]
    for j in range(1, 8):
        for _ in range(ex[j]): r = pm(r, [Fr(1), Fr(-j)])
    return r
def exact_kernel(side, idx, cx):
    """cx: dict free index-> coefficient list in x. returns common denominator exps ex, dict key-> numerator polynomial (K = num/lin(ex))"""
    sub = load_upper() if side == 'U' else {}; ex = [0]+[1]*7; fd = {}
    for a, e in sub.items():
        for b, (nu, de) in e.items(): fd[(a, b)] = factor_den(de); ex = [max(u, v) for u, v in zip(ex, fd[(a, b)][1])]
    Q = lin(ex); val = {}
    for i in idx: val[FREE[i]] = pm(cx[i], Q)
    for a, e in sub.items():
        r = [Fr(0)]
        for b, (nu, de) in e.items():
            c, x = fd[(a, b)]; n_ = [Fr(0)]*(max(m for m, _ in nu)+1)
            for m, q in nu: n_[m] = Fr(q)/c
            t = pm(n_, lin([u-v for u, v in zip(ex, x)])); r = pa(r, t if b == 'c' else pm(t, cx[b]))
        val[FREE[a]] = r
    rhsm = lin([0]+[u-1 for u in ex[1:]]); sg = 1 if side == 'L' else -1
    for z in sorted(PIV, key=lambda z: (z[0] == '1')):
        w, c, oth = PIV[z]; r = Q if w == () else ([sg*a for a in rhsm] if w == TOP else [Fr(0)])
        for q, y in oth: r = pa(r, [-q*a for a in val[y]])
        val[z] = [a/c for a in r]
    return ex, val
def strip(p):
    while len(p) > 1 and p[-1] == 0: p.pop()
    return p
def Mhat(val, name, mk, mu, B, M):
    t = '1' if mk else '0'; k = len(B); a = [len(set(w)-{K})-sum(mu) for w, _ in B]; R = [[None]*k for _ in range(k)]
    for i in range(k):
        for j in range(i, k):
            r = [Fr(0)]
            for key, c in M[i][j].items():
                s = a[i]+a[j]; assert len(c)-1 <= s; r = pa(r, pm([Fr(c[s-m]) if s-m < len(c) else Fr(0) for m in range(s+1)], val[(t, key)]))
            R[i][j] = R[j][i] = strip(r)
    return R
def bern(R, lo, hi, D):
    """Bernstein coefficient matrices of the polynomial matrix R on [lo,hi] at degree D"""
    k = len(R); out = [[[None]*k for _ in range(k)] for _ in range(D+1)]
    for i in range(k):
        for j in range(i, k):
            p = R[i][j]; q = [Fr(0)]*(D+1)                       # p(lo+(hi-lo)t)
            h = hi-lo
            for m, c in enumerate(p):
                if c:
                    for l in range(m+1): q[l] += c*comb(m, l)*lo**(m-l)*h**l
            for b in range(D+1): v = sum(q[l]*Fr(comb(b, l), comb(D, l)) for l in range(b+1)); out[b][i][j] = out[b][j][i] = v
    return out
def pd_exact(G):
    """all pivots > 0 (integer Bareiss)"""
    k = len(G); L = 1
    for r in G:
        for x in r: L = lcm(L, x.denominator)
    A = [[int(x*L) for x in r] for r in G]; prev = 1
    for p in range(k):
        if A[p][p] <= 0: return False
        for i in range(p+1, k):
            for j in range(i, k): A[i][j] = A[j][i] = (A[i][j]*A[p][p]-A[i][p]*A[p][j])//prev
        prev = A[p][p]
    return True
def fl(G):
    a = np.array([[float(x) for x in r] for r in G]); d = np.diag(a); 
    if (d <= 0).any(): return -1.0
    return np.linalg.eigvalsh(a/np.sqrt(np.outer(d, d)))[0]
def init(a): global CTX; CTX = a
def one_block(b):
    side, n0, val, maxsub = CTX; name, mk, mu, B, M = BL[b]; t0 = time.time(); R = Mhat(val, name, mk, mu, B, M)
    if side == 'U' and name == 'Ak_0':
        k = len(B); a = [len(set(w)-{K}) for w, _ in B]
        for i in range(k):            # M y = 0, y_q = n^-|q|  -> sum_q Mhat_iq x^(|q|-a_q) = 0
            s = [Fr(0)]
            for q in range(k): s = pa(s, [Fr(0)]*(len(B[q][0])-a[q])+R[i][q])
            if any(s): return name, None
        R = [r[1:] for r in R[1:]]
    D = max(len(p) for r in R for p in r)-1
    for ns in range(1, maxsub+1):
        cuts = [Fr(i, ns*n0) for i in range(ns+1)]; Bs = [g for a_, b_ in zip(cuts, cuts[1:]) for g in bern(R, a_, b_, D)]; m = min(fl(g) for g in Bs)
        if m > 1e-9: return name, dict(size=len(R), deg=D, subintervals=ns, corr_mineig=float(m), exact_PD=all(pd_exact(g) for g in Bs), seconds=round(time.time()-t0, 1))
    return name, dict(size=len(R), deg=D, subintervals=None, corr_mineig=float(m), exact_PD=False, seconds=round(time.time()-t0, 1))
def check(side, n0, val, maxsub):
    from concurrent.futures import ProcessPoolExecutor
    order = sorted(range(len(BL)), key=lambda b: -len(BL[b][3])); rep = {}
    with ProcessPoolExecutor(int(os.environ.get('WK', '10')), initializer=init, initargs=((side, n0, val, maxsub),)) as ex:
        for name, r in ex.map(one_block, order):
            if r is None: return False, 'kernel condition fails'
            rep[name] = r
    return all(r['exact_PD'] for r in rep.values()), rep
def cheb2mono(c, n0):
    """sum c_i T_i(2 n0 x - 1) -> powers of x"""
    d = len(c)-1; T = [[1.0], [-1.0, 2.0*n0]]
    for i in range(2, d+1): a = np.convolve([-2.0, 4.0*n0], T[-1]); a[:len(T[-2])] -= T[-2]; T.append(list(a))
    r = np.zeros(d+1)
    for i in range(d+1): r[:len(T[i])] += c[i]*np.array(T[i])
    return r
if __name__ == '__main__':
    t0 = time.time(); F = pickle.load(open(sys.argv[1], 'rb')); bits, ms = int(sys.argv[2]), int(sys.argv[3]); side, n0 = F['side'], int(F['n0'])
    cx = {i: [Fr(round(v*2**bits), 2**bits) for v in cheb2mono(c, F['n0'])] for i, c in zip(F['idx'], F['c'])}
    ex, val = exact_kernel(side, F['idx'], cx); ok, rep = check(side, n0, val, ms)
    if isinstance(rep, dict): [print('  ', k, v) for k, v in rep.items()]
    else: print(rep)
    print(side, 'n>=', n0, 'deg', F['d'], 'bits', bits, 'UNIFORM CERTIFICATE', 'PASS' if ok else 'FAIL', '%.1fs' % (time.time()-t0), flush=True)
    if ok and len(sys.argv) > 4:
        json.dump(dict(m=8, basis='P0: words of length <= 4 without repeated letters', side=side, n0=n0, statement='1 %s n^8/(n)_8 S_8 = averaged SOS for all real n>=%d' % ('+' if side == 'L' else '-', n0), variable='x=1/n', denominator='prod_j (1-j x)^e_j', e=ex,
                       kernel=[dict(X='A0' if z[0] == '0' else 'Ak', u=list(z[1][0]), v=list(z[1][1]), num=[str(a) for a in strip(list(p))]) for z, p in val.items()], psd={k: {a: b for a, b in v.items() if a != 'seconds'} for k, v in rep.items()}), open(sys.argv[4], 'w'))
