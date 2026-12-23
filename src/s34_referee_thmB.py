"""Hostile referee of step 32, Theorem B (k >= 7, k <= n <= 2k-7, d >= n).  Standard library only, no project import, exact arithmetic in Q(sqrt2).
 [1] matrices A_j = (I + u z_j^T + z_j u^T)^(1/2): square, positivity, average of squares
 [2] E_wo from explicit dense matrices against the three-term recurrence
 [3] the quadratic invariant as a polynomial identity      [4] all pairs with 7 <= n <= 101      [5] every step for n >= 102"""
from fractions import Fraction as Q
from math import isqrt
def say(*a): print(*a, flush=True)
class S:                                    # p + q sqrt2, p and q rational
    __slots__ = ("p", "q")
    def __init__(s, p=0, q=0): s.p, s.q = Q(p), Q(q)
    def __add__(s, o):
        if hasattr(o, 'd'): return NotImplemented
        o = o if isinstance(o, S) else S(o); return S(s.p + o.p, s.q + o.q)
    __radd__ = __add__
    def __neg__(s): return S(-s.p, -s.q)
    def __sub__(s, o): return NotImplemented if hasattr(o, 'd') else s + -(o if isinstance(o, S) else S(o))
    def __rsub__(s, o): return S(o) - s
    def __mul__(s, o):
        if hasattr(o, 'd'): return NotImplemented
        o = o if isinstance(o, S) else S(o); return S(s.p * o.p + 2 * s.q * o.q, s.p * o.q + s.q * o.p)
    __rmul__ = __mul__
    def inv(s): d = s.p ** 2 - 2 * s.q ** 2; return S(s.p / d, -s.q / d)
    def __eq__(s, o): o = o if isinstance(o, S) else S(o); return s.p == o.p and s.q == o.q
    def sign(s):
        a, b = (s.p > 0) - (s.p < 0), (s.q > 0) - (s.q < 0)
        if a == b or b == 0: return a
        if a == 0: return b
        return a if s.p ** 2 > 2 * s.q ** 2 else b          # sqrt2 irrational: no tie
    def __float__(s): return float(s.p) + float(s.q) * 2 ** .5
r2, h = S(0, 1), S(0, Q(1, 2))              # sqrt2, 1/sqrt2
def chain(n, kmax):
    rho = Q(1, n - 1); a, C, N = S(1), S(0), S(1); out = [(a, C, N)]
    for _ in range(kmax): a1 = h * (a - rho * C); C1 = C + a1 + rho * C; N = N - 2 * rho * (a * C); a, C = a1, C1; out.append((a, C, N))
    return out

# ---------- [1],[2] : coordinates (u, c_1..c_n), vector a u + sum c_i zeta e_i, zeta^2 = n/(n-1), z_j = zeta (e_j - 1/n sum e_i).
# The basis is orthogonal (weights 1, zeta^2, ...), so every operator is the transposed-weighted matrix below and the (u,u) entry is <u, . u>.
# The space has dimension n+1 and contains the fixed direction sum e_i, on which all A_j are the identity; removing it leaves dimension n.
def mats(n):
    z2 = Q(n, n - 1); D = n + 1; I = [[S(i == j) for j in range(D)] for i in range(D)]; W = [Q(1)] + [z2] * n; As = []
    for j in range(n):
        u = [Q(1)] + [Q(0)] * n; z = [Q(0)] + [Q(i == j) - Q(1, n) for i in range(n)]
        op = lambda x, y: [[x[i] * y[l] * W[l] for l in range(D)] for i in range(D)]          # x y^T
        uu, zz, uz, zu = op(u, u), op(z, z), op(u, z), op(z, u)
        assert sum(z[i] ** 2 * W[i] for i in range(D)) == 1 and sum(z[i] * W[i] for i in range(1, D)) == 0
        P = [[S(int(i == l)) - uu[i][l] - zz[i][l] for l in range(D)] for i in range(D)]        # projection off span(u,z)
        A = [[P[i][l] + h * (uu[i][l] + zz[i][l] + uz[i][l] + zu[i][l]) for l in range(D)] for i in range(D)]
        As.append((A, P, [[I[i][l] + uz[i][l] + zu[i][l] for l in range(D)] for i in range(D)]))
    assert (Q(-1, n) * 2 + n * Q(1, n * n)) * z2 == Q(-1, n - 1)       # <z_i,z_j>
    for A, _, _ in As: assert all(sum(A[i][1:], S(0)) == int(i > 0) for i in range(D))   # sum e_i is fixed
    return As, I, W
def mul(X, Y): C = list(zip(*Y)); return [[sum((a * b for a, b in zip(r, c)), S(0)) for c in C] for r in X]
def eq(X, Y): return all(a == b for r, s in zip(X, Y) for a, b in zip(r, s))
def imul(X, Y):                             # integer pairs (p, q) = p + q sqrt2, stored as two matrices
    out = []
    Xp, Xq = X; Yp, Yq = (list(zip(*M)) for M in Y); dot = lambda r, c: sum(map(int.__mul__, r, c))
    return ([[dot(r, c) + 2 * dot(s, d) for c, d in zip(Yp, Yq)] for r, s in zip(Xp, Xq)], [[dot(r, d) + dot(s, c) for c, d in zip(Yp, Yq)] for r, s in zip(Xp, Xq)])
def iadd(X, Y): return tuple([[a + b for a, b in zip(r, s)] for r, s in zip(M, N)] for M, N in zip(X, Y))
say("[1],[2] explicit matrices")
def dense(n, ks):
    As, I, W = mats(n); D = n + 1
    for A, P, R in As:                      # A = P + (1/sqrt2)(u+z)(u+z)^T, P = P^2 = P^*, so A >= 0; A^2 = I + u z^T + z u^T with eigenvalues 0, 2 on span(u,z)
        assert eq(mul(A, A), R) and eq(mul(P, P), P) and all(W[i] * A[i][l] == W[l] * A[l][i] and W[i] * P[i][l] == W[l] * P[l][i] for i in range(D) for l in range(D))
    M = [[S(0)] * D for _ in range(D)]
    for _, _, R in As: M = [[a + b for a, b in zip(r, s)] for r, s in zip(M, R)]
    assert eq(M, [[S(n * (i == j)) for j in range(D)] for i in range(D)])                        # average of A_j^2 is I, hence E_wr = I for every k
    sc = 2 * n * (n - 1); J = [tuple([[int(getattr(x, c) * sc) for x in r] for r in A] for c in "pq") for A, _, _ in As]
    assert all(S(Q(J[t][0][i][l], sc), Q(J[t][1][i][l], sc)) == As[t][0][i][l] for t in range(n) for i in range(D) for l in range(D))
    lay = {0: ([[int(i == j) for j in range(D)] for i in range(D)], [[0] * D for _ in range(D)])}; fact = 1; rec = chain(n, max(ks))
    for k in range(1, max(ks) + 1):         # lay[U] = sum over all orders of the index set U of A_last ... A_first A_first ... A_last
        new = {}
        for U, X in lay.items():
            for t in range(n):
                if not U >> t & 1: Y = imul(imul(J[t], X), J[t]); V = U | 1 << t; new[V] = iadd(new[V], Y) if V in new else Y
        lay = new; fact *= n - k + 1; tot = [0, 0]
        for X in lay.values(): tot[0] += X[0][0][0]; tot[1] += X[1][0][0]
        v = S(Q(tot[0], fact * sc ** (2 * k)), Q(tot[1], fact * sc ** (2 * k))); assert v == rec[k][2], (n, k)
        if k in ks: say("   (k,n)=(%d,%d): dense <u,E_wo u> = recurrence N_k = 1 %+.8f  (%s)" % (k, n, float(v - 1), "FAILS inequality" if (v - 1).sign() > 0 else "no violation"))
for n, ks in ((4, (3,)), (5, (4,)), (7, (7,)), (8, (8,)), (9, (8,))): dense(n, ks)

# ---------- [3] polynomials in (rho, a, C) over Q(sqrt2) ----------
class P:
    def __init__(s, d): s.d = {m: c for m, c in d.items() if not c == 0}
    def __add__(s, o): o = pol(o); return P({m: s.d.get(m, S(0)) + o.d.get(m, S(0)) for m in {*s.d, *o.d}})
    __radd__ = __add__
    def __mul__(s, o):
        o = pol(o); r = {}
        for m, c in s.d.items():
            for l, e in o.d.items(): t = tuple(x + y for x, y in zip(m, l)); r[t] = r.get(t, S(0)) + c * e
        return P(r)
    __rmul__ = __mul__
    def __sub__(s, o): return s + pol(o) * S(-1)
    def __rsub__(s, o): return pol(o) - s
def pol(x): return x if isinstance(x, P) else P({(0, 0, 0): x if isinstance(x, S) else S(x)})
R, a, C = (P({tuple(int(i == j) for j in range(3)): S(1)}) for i in range(3))
def q(a, C): return (R + r2 + 3) * a * a + 2 * (1 + R) * a * C + (pol(r2 + 1) - R) * C * C
a1 = h * (a - R * C); C1 = C + a1 + R * C; Dp = (pol(r2 - 1) - R) * (R + r2 + 2)
assert not (R * (q(a, C) - q(a1, C1)) + 2 * R * a * C * Dp).d; say("[3] -2 rho a C = (rho/D)(q(a,C) - q(a',C')) identically; summing gives N_k - 1 = (rho/D)(q(1,0) - q(alpha_k,C_k)); D > 0 for rho < sqrt2-1, i.e. n >= 4")
assert (R * (q(a, C) - q(a1, C1)) + R * a * C * Dp).d          # control
assert all((S(0, 1) - 1 - Q(1, n - 1)).sign() > 0 for n in range(4, 200))

# ---------- [4] ----------
cnt = 0; small = None
for n in range(7, 102):
    ch = chain(n, n); rho = Q(1, n - 1); Dn = (r2 - 1 - rho) * (r2 + 2 + rho); qv = lambda a, C: (r2 + 3 + rho) * a * a + 2 * (1 + rho) * a * C + (r2 + 1 - rho) * C * C
    for k in range(7, n + 1):
        x = ch[k][2] - 1; assert x * Dn == rho * (qv(S(1), S(0)) - qv(ch[k][0], ch[k][1]))
        if n <= 2 * k - 7: assert x.sign() > 0, (k, n); cnt += 1; small = min(small, float(x)) if small else float(x)
assert cnt == sum(1 for n in range(7, 102) for k in range(7, 200) if k <= n <= 2 * k - 7) == 2304; say("[4] N_k > 1 exactly for all %d pairs with 7 <= n <= 101; smallest excess %.3g" % (cnt, small))
tab = {k: [n for n in range(k, 90) if n >= 4 and (chain(n, k)[k][2] - 1).sign() > 0] for k in list(range(2, 13)) + [20, 32]}
for k, l in tab.items(): assert l == (list(range(k, l[-1] + 1)) if l else [])
say("    range of violations of this family, n < 90:", {k: (l[0], l[-1]) if l else None for k, l in tab.items()}); assert not any(tab[k] for k in range(2, 7))

# ---------- [5] n >= 102, i.e. 0 < rho <= 1/101 ----------
say("[5] n >= 102")
g = 10 ** 40; lo = Q(isqrt(2 * g * g), g); hi = lo + Q(1, g); assert lo ** 2 < 2 < hi ** 2; X = Q(1, 101)
one = pol(1); tr = one * (h + 1) + (S(1) - h) * R; det = h * (1 + R); M = ((pol(h), h * R * S(-1)), (pol(h), one + (S(1) - h) * R))
assert not (M[0][0] + M[1][1] - tr).d and not (M[0][0] * M[1][1] - M[0][1] * M[1][0] - det).d and not (h * (a - R * C) - (M[0][0] * a + M[0][1] * C)).d and not (C1 - (M[1][0] * a + M[1][1] * C)).d
disc = tr * tr - 4 * det; assert disc.d == {(0, 0, 0): S(Q(3, 2), -1), (1, 0, 0): S(1, -2), (2, 0, 0): S(Q(3, 2), -1)}
dmin = Q(3, 2) - hi + (1 - 2 * hi) * X; assert dmin > 0                                              # linear coefficient negative, quadratic one positive
t0 = one - r2 * R; cp = t0 * t0 - tr * t0 + det; assert cp.d == {(2, 0, 0): r2 + 1}                  # char. poly at 1 - sqrt2 rho is (1+sqrt2) rho^2 > 0
assert 1 - hi * X > (1 + hi / 2 + (1 - lo / 2) * X) / 2                                              # and 1 - sqrt2 rho > tr/2, so it lies ABOVE l+ (not below l-)
sd = Q(isqrt(int(dmin * g * g)), g); lp = (1 + lo / 2 + sd) / 2; lm = hi / 2 * (1 + X) / lp; assert lm / lp < Q(3, 4)
say("   l+ in [%.4f, 1 - sqrt2 rho], l- <= %.4f, l-/l+ <= %.4f, disc >= %.5f" % (lp, lm, lm / lp, dmin))
# alpha_k = C_k - ... : alpha_k = (s/(l+-l-)) [ l-^(k-1)(1+rho-l-) - l+^(k-1)(1+rho-l+) ].   (C_0 = 0, C_1 = s, alpha_j = C_j - (1+rho) C_{j-1})
for n in (102, 150, 400):
    ch = chain(n, 6); assert all(ch[j][0] == ch[j][1] - (1 + Q(1, n - 1)) * ch[j-1][1] for j in range(1, 7))
# alpha_k <= 0  <=  (l-/l+)^(k-1) (1+rho-l-) <= 1+rho-l+ ;  right >= (1+sqrt2) rho, left <= (3/4)^((n+5)/2) (1+rho)
assert all(Q(3, 4) ** (n + 5) * (1 + X) ** 2 <= ((1 + lo) * Q(1, n - 1)) ** 2 for n in (102,)) and Q(3, 4) * Q(102, 101) ** 2 < 1   # step n -> n+1: left *3/4, right *((n-1)/n)^2
gam = 1 + X - lp; eta = Q(3, 4) ** 54; ratio = gam / (lp * (1 - eta)); assert (X + hi + 3) * ratio < 2                              # k >= 54.5 when n >= 102
say("   alpha_k <= 0 and |alpha_k| <= %.4f C_k;  q(alpha_k,C_k) <= (sqrt2+1) C_k^2 because (rho+sqrt2+3)|alpha_k| <= %.3f C_k <= 2(1+rho) C_k" % (ratio, (X + hi + 3) * ratio))
e = Q(1); t = Q(1)
for j in range(1, 30): t = t * lo / j; e += t                                                        # e <= exp(sqrt2)
top = (hi + 1) / (2 * dmin) / e; assert top < lo + 3; say("   C_k^2 <= l+^(2k)/(2 disc) <= exp(-2 sqrt2 rho k)/(2 disc), 2k rho >= (n+7)/(n-1) > 1:  q <= %.4f < %.4f < q(1,0)" % (top, lo + 3))
for n in (102, 103, 150, 257, 400):                                                                  # direct exact spot checks beyond the finite range
    ch = chain(n, n); rho = Q(1, n - 1)
    for k in {(n + 8) // 2, 3 * n // 4, n}:
        al, c, N = ch[k]; assert (N - 1).sign() > 0 and al.sign() <= 0 and c.sign() > 0 and ((r2 + 3 + rho) * al * al + 2 * (1 + rho) * al * c + (r2 + 1 - rho) * c * c - (r2 + 1) * c * c).sign() <= 0
say("   exact spot checks at n = 102, 103, 150, 257, 400\nALL PASS")
