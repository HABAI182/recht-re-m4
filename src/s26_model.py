"""Exact integer model behind AutoMath/WeakVarK2Sharp (own derivation, no project import).
Vectors: (f, X), X an n x n table with zero diagonal.  Par = (n, D, h0..h2, e1..e7):
 g_a  = D phi + [p!=q] (h0 [p=a] + h1 [q=a] + h2)
 w_ac = [p!=q] (e1 [p=a,q=c] + e2 [p=c,q=a] + e3 [p=a] + e4 [q=a] + e5 [p=c] + e6 [q=c] + e7)  for c != a, and 0 for c = a.
A form is K(f,X) = ff f^2 + fs f S + ss S^2 + rr sum R^2 + rc sum R C + cc sum C^2 + nn sum X^2 + mm sum X X^T."""
import random
from collections import namedtuple
Par = namedtuple('Par', 'n D h0 h1 h2 e1 e2 e3 e4 e5 e6 e7')
Form = namedtuple('Form', 'ff fs ss rr rc cc nn mm')
ONE = Form(1, 0, 0, 0, 0, 0, 1, 0)
def quad(n, q, s, u, v):
    """sum_p (u0 d_p + u1 y_p + u2)(v0 d_p + v1 y_p + v2) as (coefficients evaluated); sum d = 1, sum y = s, sum y^2 = q, sum d y = 0"""
    return u[0]*v[0]+u[0]*v[2]+u[2]*v[0]+u[1]*v[1]*q+(u[1]*v[2]+u[2]*v[1])*s+n*u[2]*v[2]
def local(p, k):
    """K(x g_a + sum_c y_c w_ac) = xx x^2 + xs x s + ss s^2 + qq q"""
    n = p.n
    def val(x, s, q):
        A, B, C = x*p.h0+s*p.e3, x*p.h1+s*p.e4, x*p.h2+s*p.e7
        R = (p.e1*s+n*A-(A+B), p.e2+n*p.e5-(p.e5+p.e6), B+n*C+p.e6*s-C)
        K = (p.e2*s+n*B-(A+B), p.e1+n*p.e6-(p.e5+p.e6), A+n*C+p.e5*s-C)
        S = R[0]+R[1]*s+n*R[2]
        dg = (A+B, p.e5+p.e6, C); Q = lambda u, v: quad(n, q, s, u, v)
        a, b, c = (0, p.e2, B), (p.e1, 0, p.e6), (A, p.e5, C)       # row p of the full table: a_p d_q + b_p y_q + c_p
        a2, b2, c2 = (0, p.e1, A), (p.e2, 0, p.e5), (B, p.e6, C)    # transposed table
        two = lambda a, b, c, d, e, f: Q(a, d)+Q(a, f)+Q(c, d)+Q(b, e)*q+(Q(b, f)+Q(c, e))*s+n*Q(c, f)
        N = two(a, b, c, a, b, c)-Q(dg, dg); M = two(a, b, c, a2, b2, c2)-Q(dg, dg); f = p.D*x
        return k.ff*f*f+k.fs*f*S+k.ss*S*S+k.rr*Q(R, R)+k.rc*Q(R, K)+k.cc*Q(K, K)+k.nn*N+k.mm*M
    return val
if __name__ == '__main__':
    rnd = random.Random(1)
    for n in (4, 5, 6):
        for _ in range(5):
            r = lambda: rnd.randint(-5, 5); p = Par(n, *[r() for _ in range(11)]); k = Form(*[r() for _ in range(8)])
            y = [r() for _ in range(n)]; x = r(); a = 1; y[a] = 0; s = sum(y); q = sum(t*t for t in y); d = lambda i, j: int(i == j)
            u = [[0 if i == j else x*(p.h0*d(i, a)+p.h1*d(j, a)+p.h2)+sum(y[c]*(p.e1*d(i, a)*d(j, c)+p.e2*d(i, c)*d(j, a)+p.e3*d(i, a)+p.e4*d(j, a)+p.e5*d(i, c)+p.e6*d(j, c)+p.e7) for c in range(n) if c != a) for j in range(n)] for i in range(n)]
            f = p.D*x; R = [sum(z) for z in u]; C = [sum(u[i][j] for i in range(n)) for j in range(n)]; S = sum(R); dot = lambda u, v: sum(a*b for a, b in zip(u, v))
            K = k.ff*f*f+k.fs*f*S+k.ss*S*S+k.rr*dot(R, R)+k.rc*dot(R, C)+k.cc*dot(C, C)+sum(k.nn*u[i][j]**2+k.mm*u[i][j]*u[j][i] for i in range(n) for j in range(n))
            assert K == local(p, k)(x, s, q)
    print('local form ok')
def step(p, k):
    """coefficients of sum_a K(A_a v)"""
    v = local(p, k); xx = v(1, 0, 0); ss = v(0, 1, 0); qq = v(0, 0, 1); xs = v(1, 1, 0)-xx-ss; n = p.n
    h = (p.h0, p.h1, p.h2); t = (p.e1+(n-1)*p.e3-p.e5, p.e2+(n-1)*p.e4-p.e6, p.e5+p.e6+(n-1)*p.e7)
    P = (p.e3, p.e4, p.e7); O = (p.e5, p.e6, 0); d = (p.e3+p.e5, p.e4+p.e6, p.e7); R = (1, 0, 0); C = (0, 1, 0)
    rr = lambda u, v: u[0]*v[0]; rc = lambda u, v: u[0]*v[1]+u[1]*v[0]; cc = lambda u, v: u[1]*v[1]
    sS = lambda u, v: (u[0]+u[1])*v[2]+u[2]*(v[0]+v[1])+n*u[2]*v[2]
    tot = lambda F: xx*F(h, h)+xs*F(h, t)+ss*F(t, t)+qq*(2*p.e1*(F(P, R)+F(O, C))+2*p.e2*(F(P, C)+F(O, R))+n*F(P, P)+n*F(O, O)-F(d, d))
    return Form(n*p.D**2*xx, p.D*(2*xx*(h[0]+h[1]+n*h[2])+xs*(t[0]+t[1]+n*t[2])), tot(sS)+2*qq*(P[0]+P[1]+n*P[2])*(p.e5+p.e6),
                tot(rr), tot(rc), tot(cc), qq*(p.e1**2+p.e2**2), 2*qq*p.e1*p.e2)
def move(p, v):
    """A_a on the vector (f; h1 on (a,*), h2 on (*,a), h3 elsewhere)"""
    f, u, v_, z = v; n = p.n; g0, g1, g2 = p.h0+p.h2, p.h1+p.h2, p.h2
    ac = p.e1+p.e3+p.e6+p.e7; ca = p.e2+p.e4+p.e5+p.e7; ax = p.e3+p.e7; xa = p.e4+p.e7; cx = p.e5+p.e7; xc = p.e6+p.e7; xx = p.e7
    x = p.D*f+(n-1)*(g0*u+g1*v_)+(n-1)*(n-2)*g2*z
    y = (ac+(n-2)*ax)*u+(ca+(n-2)*xa)*v_+(n-2)*(cx+xc+(n-3)*xx)*z
    return p.D*x, g0*x+(ac+(n-2)*ax)*y, g1*x+(ca+(n-2)*xa)*y, g2*x+(cx+xc+(n-3)*xx)*y
def conds(p, mu, f, r):
    """integers that must be positive; psi = (f; r, r, r)"""
    n = p.n; k = step(p, step(p, ONE)); a, b = mu-k.nn-k.mm, mu-k.nn+k.mm          # weights of (N+M)/2 and (N-M)/2
    # N+M >= (U2 - 2 S^2/(n-1))/(n-2), N-M >= D2/n ; everything times m = 2n(n-1)(n-2)
    m = 2*n*(n-1)*(n-2); r11 = n*(n-1)*a+(n-1)*(n-2)*b-m*k.rr; r12 = 2*n*(n-1)*a-2*(n-1)*(n-2)*b-m*k.rc; r22 = n*(n-1)*a+(n-1)*(n-2)*b-m*k.cc
    sS = -2*n*a-m*k.ss; ff = m*(mu-k.ff); fs = -m*k.fs; t = n*sS+r11+r12+r22
    S = n*(n-1)*r; val = k.ff*f*f+k.fs*f*S+k.ss*S*S+n*(n-1)**2*r*r*(k.rr+k.rc+k.cc)+n*(n-1)*r*r*(k.nn+k.mm)
    w = move(p, move(p, (f, r, r, r))); sq = lambda v: v[0]**2+(n-1)*(v[1]**2+v[2]**2)+(n-1)*(n-2)*v[3]**2
    ex = n*(val-n*sq(w))-(n-1)*mu*(f*f+n*(n-1)*r*r)
    return dict(a=a, b=b, r11=r11, dr=4*r11*r22-r12**2, ff=ff, dt=4*ff*t-n*fs**2, ex=ex), val, k
if __name__ == '__main__':
    for n in (4, 5, 6):
        for _ in range(4):
            r = lambda: rnd.randint(-4, 4); p = Par(n, *[r() for _ in range(11)]); k = Form(*[r() for _ in range(8)]); d = lambda i, j: int(i == j); I = range(n)
            G = [(p.D, [[0 if i == j else p.h0*d(i, a)+p.h1*d(j, a)+p.h2 for j in I] for i in I]) for a in I]
            W = [[(0, [[0 if i == j else p.e1*d(i, a)*d(j, c)+p.e2*d(i, c)*d(j, a)+p.e3*d(i, a)+p.e4*d(j, a)+p.e5*d(i, c)+p.e6*d(j, c)+p.e7 for j in I] for i in I]) for c in I if c != a] for a in I]
            ip = lambda u, v: u[0]*v[0]+sum(u[1][i][j]*v[1][i][j] for i in I for j in I)
            def A(a, v):
                L = [G[a]]+W[a]; c = [ip(z, v) for z in L]; return sum(x*z[0] for x, z in zip(c, L)), [[sum(x*z[1][i][j] for x, z in zip(c, L)) for j in I] for i in I]
            def K(k, v):
                f, u = v; R = [sum(z) for z in u]; C = [sum(u[i][j] for i in I) for j in I]; S = sum(R); dot = lambda u, v: sum(a*b for a, b in zip(u, v))
                return k.ff*f*f+k.fs*f*S+k.ss*S*S+k.rr*dot(R, R)+k.rc*dot(R, C)+k.cc*dot(C, C)+sum(k.nn*u[i][j]**2+k.mm*u[i][j]*u[j][i] for i in I for j in I)
            v = (r(), [[0 if i == j else r() for j in I] for i in I]); assert sum(K(k, A(a, v)) for a in I) == K(step(p, k), v)
            E = lambda z: (z[0], [[0 if i == j else z[1] if i == 1 else z[2] if j == 1 else z[3] for j in I] for i in I]); z = (r(), r(), r(), r()); assert A(1, E(z)) == E(move(p, z))
            z = (r(), r()); c, val, k2 = conds(p, 7, *z); psi = E((z[0], z[1], z[1], z[1])); assert val == sum(K(ONE, A(a, A(b, psi))) for a in I for b in I)
    print('step, move, value ok')
    import json, sys, math
    from fractions import Fraction as F
    def par(n, g, w):
        ac, ca, ax, xa, cx, xc, xx = w; v = [F(1), g[0]-g[2], g[1]-g[2], g[2], ac-ax-xc+xx, ca-xa-cx+xx, ax-xx, xa-xx, cx-xx, xc-xx, xx]; D = math.lcm(*[z.denominator for z in v]); return Par(n, *[int(z*D) for z in v]), D
    for n in range(39, 50):
        J = json.load(open('workspace/s23_k2_witness_n%d.json' % n)); p, D = par(n, [F(x) for x in J['g']], [F(x) for x in J['w']]); mu = math.floor(F(J['mu'])*D**8); q = F(J['psi']); c, val, k = conds(p, mu, q.denominator, q.numerator)
        print(n, D, all(z > 0 for z in c.values()), {i: '%.2e' % float(F(z, mu*(q.denominator**2*n*n if i == 'ex' else 2*n**3 if i in ('r11', 'ff') else 1)) if i not in ('dr', 'dt') else F(z, (mu*2*n**3)**2)) for i, z in c.items()})
