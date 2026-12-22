"""One family of counterexamples for k = 2 and every integer 39 <= n <= 56^4 = 9834496, d >= 1+n(n-1).  Exact integer polynomials in t = n^(1/4).
(For n >= 10^8 this family is no longer a counterexample; n >= 52 is covered by the Lean theorem AutoMath.WeakVarK2.target_proof.)
V = R phi + R^(ordered pairs).  A_a = alpha g_a g_a^T + beta sum_{c != a} w_ac w_ac^T (alpha, beta > 0, so A_a >= 0),
 w_ac = p0 on (a,c), p1 on row c, p2 on (a,x) and (x,c), p3 on (x,a), 0 elsewhere (x not in {a,c});  g_a = E phi + X0 row_a + X1 column_a + X2 (rest).
p, alpha, beta, X, E are polynomials in t, given in `family`; X lies in the kernel of the linear part of <phi,T 1>.
Criterion (2x2 minors only), lam = T11 (1+1/V), T11 = <phi,T phi>, lam0 = (1-1/n) lam:
 (a) lam - T > 0 on the four isotypic parts;  (b) lam0 > W22 and (lam0-W11)(lam0-W22) < W12^2, so lam_max(W) > lam0.
Each inequality is a polynomial inequality on 2.498 <= t <= 56, proved by Descartes' rule with exact bisection.  usage: no arguments; exit code 0 iff proved"""
import sys, time
from fractions import Fraction as F
import s24_k2_uniform_pairs_alg as U
A0, B0 = F(2498, 1000), 56                       # 2.498^4 < 39
class P:
    """integer polynomial, dense coefficient list, product by Kronecker substitution"""
    __slots__ = ('c',)
    def __init__(s, c):
        c = list(c)
        while c and c[-1] == 0: c.pop()
        s.c = c
    def __add__(s, o):
        if isinstance(o, E1): return NotImplemented
        if not isinstance(o, P): o = P([o])
        a, b = (s.c, o.c) if len(s.c) >= len(o.c) else (o.c, s.c); return P([x+y for x, y in zip(a, b)]+a[len(b):])
    __radd__ = __add__
    def __neg__(s): return P([-x for x in s.c])
    def __sub__(s, o): return s+(-o)
    def __rsub__(s, o): return (-s)+o
    def __mul__(s, o):
        if isinstance(o, E1): return NotImplemented
        if not isinstance(o, P): return P([x*o for x in s.c])
        if not s.c or not o.c: return P([])
        if len(s.c) == 1: return P([x*s.c[0] for x in o.c])
        if len(o.c) == 1: return P([x*o.c[0] for x in s.c])
        b = (max(abs(x) for x in s.c).bit_length()+max(abs(x) for x in o.c).bit_length()+min(len(s.c), len(o.c)).bit_length()+9)//8; m = len(s.c)+len(o.c)-1
        def pack(c):
            p = b''.join((x if x > 0 else 0).to_bytes(b, 'little') for x in c); q = b''.join((-x if x < 0 else 0).to_bytes(b, 'little') for x in c); return int.from_bytes(p, 'little')-int.from_bytes(q, 'little')
        v = pack(s.c)*pack(o.c); sg = v < 0; y = abs(v).to_bytes(b*m+1, 'little'); h = 1 << (8*b-1); M = 1 << (8*b); out = []; cy = 0
        for i in range(m):
            z = int.from_bytes(y[i*b:(i+1)*b], 'little')+cy; cy = 0
            if z >= h: z -= M; cy = 1
            out.append(-z if sg else z)
        return P(out)
    __rmul__ = __mul__
    def __call__(s, x):
        r = 0
        for c in reversed(s.c): r = r*x+c
        return r
class E1:
    """first-order truncated: a + b e"""
    __slots__ = ('a', 'b')
    def __init__(s, a, b=0): s.a, s.b = a, b
    def __add__(s, o): return E1(s.a+o.a, s.b+o.b) if isinstance(o, E1) else E1(s.a+o, s.b)
    __radd__ = __add__
    def __neg__(s): return E1(-1*s.a, -1*s.b)
    def __sub__(s, o): return s+(-1*o)
    def __rsub__(s, o): return (-1*s)+o
    def __mul__(s, o): return E1(s.a*o.a, s.a*o.b+s.b*o.a) if isinstance(o, E1) else E1(s.a*o, s.b*o)
    __rmul__ = __mul__
def scaled_forms(which, n, g0, g, w, al, be):
    """T, Q for A = al g g^T + be sum w w^T, g = (g0 on phi, g on pairs)"""
    old = U.apply
    def apply(a, v, k, n, g_, w_):
        f, X = v; z = (0, X); t, Y = old(a, z, k, n, (0, 0, 0), w_)                              # sum_c w <w,v>
        m = n-k; K = range(k+1); R = C = 0; mult = lambda q: 1 if q < k else m
        for q in K:
            if q != a: R = R+mult(q)*X[a][q]; C = C+mult(q)*X[q][a]
        S = 0
        for p in K:
            for q in K:
                if p == q < k: continue
                h = (m*(m-1) if p == q else m) if k in (p, q) else 1; S = S+h*X[p][q]
        s = al*(g0*f+g[0]*R+g[1]*C+g[2]*(S-R-C))
        return s*g0, [[0 if p == q < k else be*Y[p][q]+s*(g[0] if p == a else g[1] if q == a else g[2]) for q in K] for p in K]
    U.apply = apply
    try: return U.forms(*which, n, g, w)
    finally: U.apply = old
def family(t, logE=None):
    """integer data; t is a number or P([0,1])"""
    t2 = t*t; t3 = t2*t; t5 = t3*t2; L = 932*t2+18822; D = 1000*t5*L; q = 246*t2+2437*t-2167
    w = [D, 1053*t2*L, -1000000*t3, -1*((1046*t-397)*L), 1053*t2*L, -1000000*t3, 0]; R = -165*t2+488*t-1745; n = t2*t2; al = q*D*D; be = 1000*t3
    return n, w, al, be, 1000*t2, R
def kernel_vector(n, w, al, be, a, R):
    tau = []
    for i in range(3):
        G, T, Q = scaled_forms(U.TRIV, n, 1, [E1(0, 1 if j == i else 0) for j in range(3)], w, al, be); z = T[0][1]; tau.append(z.b)
    return tau
def build():
    """the seven integer polynomials that must be positive, with X reduced by the common factor of the kernel vector"""
    import sympy as sp
    t = P([0, 1]); n, w, al, be, a, R = family(t); x = sp.symbols('t'); tau = [sp.Poly(z.c[::-1], x) for z in kernel_vector(n, w, al, be, a, R)]; g = sp.gcd(sp.gcd(tau[0], tau[1]), tau[2])
    tau = [P([int(c) for c in sp.quo(z, g).all_coeffs()[::-1]]) for z in tau]; X = [-1*(a*tau[1]+R*tau[2]), a*tau[0], R*tau[0]]; E = P([0]*53+[10**42]); V = P([0]*22+[10]); return n, w, al, be*E*E, E, X, V
def quantities(n, w, al, be, E, X, V):
    f = lambda Z: scaled_forms(Z, n, E, X, w, al, be); N = n*(n-1)
    G, T, Q = scaled_forms(U.TRIV, n, E, X, w, al, be); T11, T12, T22 = T[0][0], T[0][1], T[1][1]; W11, W12, W22 = T11-Q[0][0], T12-Q[0][1], T22-Q[1][1]; l = (V+1)*T11; L0 = (n-1)*l; nV = n*V; c = l*N-V*T22; d = L0*N-nV*W22
    out = {'T22 < lam': c, 'det(lam-T) > 0 on the trivial part': T11*c-V*V*T12*T12, 'W22 < lam0': d, 'det(lam0-W) < 0': nV*nV*W12*W12-(L0-nV*W11)*d}
    G, T, Q = f(U.STD); M = [[l*G[i][j]-V*T[i][j] for j in (0, 1)] for i in (0, 1)]; out['std (1,1) entry'] = M[0][0]; out['std determinant'] = M[0][0]*M[1][1]-M[0][1]*M[0][1]
    G, T, Q = f(U.S2); out['(n-2,2)'] = l*G[0][0]-V*T[0][0]; G, T, Q = f(U.S11); out['(n-2,1,1)'] = l*G[0][0]-V*T[0][0]; out['alpha > 0'] = al+0*V; return out
def shift1(c):
    c = c[:]; m = len(c)
    for i in range(m-1):
        for j in range(m-2, i-1, -1): c[j] += c[j+1]
    return c
def positive(poly, a, b):
    """f > 0 on [a,b]: returns number of intervals used; raises if a sign change is certain.  g(y) = f(a+(b-a)y); (1+x)^m g(1/(1+x)) with positive coefficients => g > 0 on (0,1]"""
    c = poly.c; z = next(i for i, x in enumerate(c) if x); c = c[z:]; m = len(c)-1; a, b = F(a), F(b); q = a.denominator*b.denominator; u, v = int(a*q), int((b-a)*q)
    h = [x*q**(m-i) for i, x in enumerate(c)]; h = [x*u**i for i, x in enumerate(h)]; h = shift1(h); h = [F(x*v**i, u**i) for i, x in enumerate(h)]; assert all(x.denominator == 1 for x in h); stack = [([int(x) for x in h], 0)]; k = 0
    while stack:
        g, dep = stack.pop(); k += 1
        if g[0] <= 0 or sum(g) <= 0 or dep > 40: raise ValueError('not positive or too deep')
        s = shift1(g[::-1])
        if all(x >= 0 for x in s) and s[0] > 0 and s[-1] > 0: continue
        l = [x << (m-i) for i, x in enumerate(g)]; stack += [(l, dep+1), (shift1(l), dep+1)]
    return m, k
def control(a, b, n):
    """on [a,b], which contains a point where the family is no counterexample, some inequality must be rejected, and direct evaluation at t = n must reject too"""
    D = build(); q = quantities(*D); rej = []
    for k in ('det(lam-T) > 0 on the trivial part', 'det(lam0-W) < 0', 'T22 < lam', 'std determinant'):
        try: positive(q[k], a, b)
        except ValueError: rej.append(k)
    return bool(rej) and any(q[k](F(n)) <= 0 for k in rej), rej
def work(name):
    t0 = time.time(); f = quantities(*build())[name]
    try: m, k = positive(f, A0, B0); return name, m, k, True, time.time()-t0
    except ValueError as e: return name, len(f.c)-1, str(e), False, time.time()-t0
NAMES = ['T22 < lam', 'det(lam-T) > 0 on the trivial part', 'W22 < lam0', 'det(lam0-W) < 0', 'std (1,1) entry', 'std determinant', '(n-2,2)', '(n-2,1,1)', 'alpha > 0']
def crosscheck():
    """polynomials against direct rational evaluation of the matrices at t = 5/2, 3, 7"""
    D = build(); q = quantities(*D); assert set(q) == set(NAMES)
    for t in (F(5, 2), F(3), F(7)):
        num = quantities(*[[z(t) if isinstance(z, P) else z for z in y] if isinstance(y, list) else y(t) for y in D])
        if any(q[k](t) != num[k] for k in NAMES): return False
    return True
if __name__ == '__main__':
    from concurrent.futures import ProcessPoolExecutor
    assert A0**4 < 39
    with ProcessPoolExecutor(12) as ex:
        cc = ex.submit(crosscheck); ok = True; cs = [ex.submit(control, F(12, 5), 56, F(12, 5)), ex.submit(control, F(2498, 1000), 110, 110)]
        for r in ex.map(work, NAMES): ok &= r[3]; print('%-38s degree %5d  intervals %s  %s  %.0fs' % (r[0], r[1], r[2], 'PASS' if r[3] else 'FAIL', r[4]), flush=True)
        for nm, z in zip(('t from 2.4 (n = 33)', 't up to 110 (n = 1.5e8)'), cs): z = z.result(); ok &= z[0]; print('control, interval extended to', nm, 'rejected:', z[0], z[1])
        c = cc.result(); ok &= c; print('polynomials agree with direct evaluation:', c)
    print('PROVED for 39 <= n <= %d' % B0**4 if ok else 'NOT PROVED'); sys.exit(0 if ok else 1)
