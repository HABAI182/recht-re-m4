"""Audit of s24_k2_uniform_pairs.py.  (1) reduced forms = full-vector integer operators at n = 39, 45, 50, 51, family data with t rounded;
(2) the nine polynomials = evaluation of the same quantities with the exact integer n in Q[t]/(t^4-n), and their signs at t = n^(1/4);
(3) positivity on [2.498, 56] by a separately written Descartes test (substitution t = (a+b x)/(1+x)).  usage: none"""
import sys, time
from fractions import Fraction as F
from decimal import Decimal, getcontext
from concurrent.futures import ProcessPoolExecutor
import s24_k2_uniform_pairs as S, s24_k2_uniform_pairs_alg as U, s24_k2_pair_referee as R
NS = (39, 45, 50, 51); KIND = {'(n)': U.TRIV, '(n-1,1)': U.STD, '(n-2,2)': U.S2, '(n-2,1,1)': U.S11}
class Q4:
    """Z[t]/(t^4-n)"""
    N = 0
    def __init__(s, c): s.c = c
    def co(s, o): return o if isinstance(o, Q4) else Q4([o, 0, 0, 0])
    def __add__(s, o): o = s.co(o); return Q4([x+y for x, y in zip(s.c, o.c)])
    __radd__ = __add__
    def __neg__(s): return Q4([-x for x in s.c])
    def __sub__(s, o): return s+(-s.co(o))
    def __rsub__(s, o): return (-s)+o
    def __mul__(s, o):
        o = s.co(o); r = [0]*7
        for i, x in enumerate(s.c):
            for j, y in enumerate(o.c): r[i+j] += x*y
        return Q4([r[i]+(Q4.N*r[i+4] if i < 3 else 0) for i in range(4)])
    __rmul__ = __mul__
def red(p, n):
    r = [0]*4
    for i, x in enumerate(p.c if isinstance(p, S.P) else [p]): r[i%4] += x*n**(i//4)
    return Q4(r)
def full(job):
    n, kind = job; t = F(round(n**.25*1000), 1000); _, w, al, be, a, _ = S.family(t); s = F(round((float(be)/float(al))**.5*float(w[0])*10**5), 10**5)
    w = [F(round(float(x)/float(w[0])*10**6), 10**6)*s for x in w]; g = [F(3, 1000), F(33, 10**4), F(1, 10**4)]; m = R.Model(n, g, w); vs = R.isotypic(n)[kind]
    al, g0, h = 4, 3, F(1, 2); G, T, Q = S.scaled_forms(KIND[kind], n, g0, [3*x for x in g], [x*2 for x in w], al, F(9)); c = F(36**4)       # 4*9 g g^T + 9*4 w w^T = 36 A
    ok = True
    for j, v in enumerate(vs):
        Tv, Qv = m.TQ(v)
        for i, u in enumerate(vs): ok &= G[i][j] == R.ip(u, v) and T[i][j] == c*F(R.ip(u, Tv), m.D**8) and Q[i][j] == c*F(R.ip(u, Qv), m.D**8)
    return n, kind, ok
def ring(n):
    D = S.build(); q = S.quantities(*D); Q4.N = n; E = S.quantities(*[[red(z, n) for z in y] if isinstance(y, list) else red(y, n) for y in D]); assert set(q) == set(S.NAMES); getcontext().prec = 3000; t = Decimal(n).sqrt().sqrt()
    return n, all(red(q[k], n).c == E[k].c for k in q), all(sum(Decimal(x)*t**i for i, x in enumerate(E[k].c)) > 0 for k in q)
def descartes(k):
    c = S.quantities(*S.build())[k].c; m = len(c)-1; a, b, den = 1249, 28000, 500                             # t = (a+b x)/(500 (1+x))
    r = [0]; pw = [1]                                                                                         # sum c_i (a+bx)^i (500(1+x))^(m-i), Horner from the top
    for i in range(m, -1, -1):
        s = [0]*(m-i+1)
        for j, x in enumerate(r):
            if x: s[j] += a*x; s[j+1] += b*x
        r = [x+c[i]*y for x, y in zip(s, pw)]; pw = [den*(x+y) for x, y in zip(pw+[0], [0]+pw)]
    return k, m, min(r) >= 0 and r[0] > 0 and r[-1] > 0
if __name__ == '__main__':
    t0 = time.time(); ok = F(1249, 500)**4 < 39 and 56**4 == 9834496
    with ProcessPoolExecutor(12) as ex:
        a = [ex.submit(full, (n, k)) for n in reversed(NS) for k in KIND]; b = [ex.submit(ring, n) for n in NS]; c = [ex.submit(descartes, k) for k in S.NAMES]
        for f in c: k, m, r = f.result(); ok &= r; print('all Descartes coefficients >= 0 on [2.498,56]: %-38s degree %d %s' % (k, m, r), flush=True)
        for f in b: n, r, s = f.result(); ok &= r and s; print('n', n, 'polynomials = exact ring evaluation:', r, ' all nine > 0:', s, flush=True)
        for f in a: n, k, r = f.result(); ok &= r; print('n', n, k, 'reduced forms = full-vector integers:', r, flush=True)
    print('ALL PASS' if ok else 'FAILED', '%.0fs' % (time.time()-t0)); sys.exit(0 if ok else 1)
