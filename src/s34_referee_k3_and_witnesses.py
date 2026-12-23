"""Hostile referee of step 32: witnesses k = 3..6, k = 3 for all n >= 12888, k = 3 certificates n = 3..77.  Standard library only, no project import.
usage:  (no argument) everything, certificates at the representative n     |     cert n [n ...]  certificates only     |     direct n  full word space, no symmetry (n = 3, 4)
All decisions are exact.  Floats occur only to guess a congruence W; W G W^T is then recomputed in integers and shown strictly diagonally dominant, which proves G > 0."""
import sys, os, json, random
from fractions import Fraction as Q
from itertools import permutations, product
from math import isqrt, factorial, lcm
from operator import mul as _m
WS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "workspace"); rnd = random.Random(3434)
def say(*a): print(*a, flush=True)
def ff(a, r):
    p = 1
    for i in range(r): p *= a - i
    return p
def psd(M):
    """exact: symmetric elimination, M >= 0"""
    M = [[Q(c) for c in r] for r in M]
    for i in range(len(M)):
        d = M[i][i]
        if d < 0 or (d == 0 and any(M[i][i:])): return False
        if d:
            for j in range(i + 1, len(M)):
                if M[j][i]: t = M[j][i] / d; M[j] = [a - t * b for a, b in zip(M[j], M[i])]
    return True

# ================= A. witnesses =================
class Wit:
    def __init__(s, k, m, N, z, a, b, x, g, eps):
        s.k, s.m, s.N, s.z, s.x, s.g, s.eps = k, m, N, z, x, g, eps; s.K = k - 1; s.n = 2 + 2 * sum(m) + N + z
        assert len(m) == len(a) == len(b) == k - 2 and g > 0 and N >= 1 and z >= 0 and min(m, default=0) >= 0 and s.n >= k
        s.hops = [(l, sg * bb, aa, mm) for l, (aa, bb, mm) in enumerate(zip(a, b, m)) for sg in (1, -1)]          # w = aa v_l + bb v_{l+1}
def ewo(w):
    """<phi,E_wo phi>, finite eps. Letters are drawn one by one; while the state is a multiple of phi every non-probe fixes it, so its identity is left unrevealed (exchangeability)."""
    k, n, K, N, M = w.k, w.n, w.K, w.N, w.n - 2; J = len(w.hops); cap = [h[3] for h in w.hops] + [N, w.z]
    def go(c, v, e, i, probes, used, su):
        if i == k: return c * c + sum(t * t for t in v) + e * e
        T = n - i; res = Q(0)
        for s in probes: y = c + s * w.eps * v[0]; res += go(y, (s * w.eps * y,) + (Q(0),) * (K - 1), Q(0), i + 1, tuple(p for p in probes if p != s), used, su) / T
        q = Q(T - len(probes), T); zero = (Q(0),) * K
        if not any(v) and not e: return res + q * go(c, zero, Q(0), i + 1, probes, used, su)
        for t in range(J + 2):
            left = cap[t] - used[t]
            if left <= 0: continue
            nv, ne = zero, Q(0)
            if t < J:
                l, bb, aa, _ = w.hops[t]; y = aa * v[l] + bb * v[l + 1]; nv = tuple(y * aa if i2 == l else y * bb if i2 == l + 1 else Q(0) for i2 in range(K))
            elif t == J: y = w.g * w.x * v[K-1]; nv = (Q(0),) * (K - 1) + (y * w.x,); ne = y            # a new e_r, orthogonal to the old one
            res += q * Q(left, M - su) * go(c, nv, ne, i + 1, probes, used[:t] + (used[t] + 1,) + used[t+1:], su + 1)
        return res
    return go(Q(1), (Q(0),) * K, Q(0), 0, (1, -1), (0,) * (J + 2), 0)
def ewr(w):
    """Psi^k(I) = [M on phi+chain | c_i between b_i and every e_r | p I + q J on R^N]; no sign symmetry assumed"""
    D = w.K + 1; M = [[Q(i == j) for j in range(D)] for i in range(D)]; c = [Q(0)] * D; p, q = Q(1), Q(0); N, x, g, n = w.N, w.x, w.g, w.n
    for _ in range(w.k):
        R = [[Q(0)] * D for _ in range(D)]
        def conj(L, mult):                                      # A = sum of u u^T over u in L, all inside phi+chain
            ip = [[sum(u[i] * M[i][j] * v[j] for i in range(D) for j in range(D) if u[i] and v[j]) for v in L] for u in L]
            for a, u in enumerate(L):
                for b, v in enumerate(L):
                    if ip[a][b]:
                        for i in range(D):
                            for j in range(D): R[i][j] += mult * ip[a][b] * u[i] * v[j]
        E = lambda *t: [Q(dict(t).get(i, 0)) for i in range(D)]; phi = E((0, 1))
        for s in (1, -1): conj([E((0, 1), (1, s * w.eps))], 1)
        for l, bb, aa, mm in w.hops: conj([phi, E((l + 1, aa), (l + 2, bb))], mm)
        conj([phi], w.z); K = D - 1
        al, be, ga = M[0][0], x * M[0][K] + c[0], x * x * M[K][K] + 2 * x * c[K] + p + q
        R[0][0] += N * al; R[0][K] += g * be * N * x; R[K][0] += g * be * N * x; R[K][K] += g * g * ga * N * x * x
        c = [Q(0)] * D; c[0] = g * be / n; c[K] += g * g * ga * x / n; p, q = g * g * ga / n, Q(0); M = [[t / n for t in r] for r in R]
    return M, c, p, q
def top_is_phi(w, X):
    M, c, p, q = X; r = M[0][0]; N = w.N; K = w.K
    if any(M[0][1:]) or c[0]: return False
    G = [[(r if i == j else 0) - M[i + 1][j + 1] for j in range(K)] + [-N * c[i + 1]] for i in range(K)] + [[-N * c[j + 1] for j in range(K)] + [N * (r - p - N * q)]]
    return psd(G) and (N == 1 or r >= p)
def densemats(w):
    d = w.k + w.N
    def op(L): return [[sum((g * u[i] * u[j] for g, u in L), Q(0)) for j in range(d)] for i in range(d)]
    E = lambda *t: [Q(dict(t).get(i, 0)) for i in range(d)]; phi = (1, E((0, 1))); A = [op([(1, E((0, 1), (1, s * w.eps)))]) for s in (1, -1)]
    for l, bb, aa, mm in w.hops: A += [op([phi, (1, E((l + 1, aa), (l + 2, bb)))])] * mm
    return A + [op([phi, (w.g, E((w.K, w.x), (w.K + 1 + r, 1)))]) for r in range(w.N)] + [op([phi])] * w.z
def dense_avgs(A, k):
    n, d = len(A), len(A[0]); mm = lambda X, Y: [[sum((a * b for a, b in zip(r, c) if a and b), Q(0)) for c in zip(*Y)] for r in X]; add = lambda X, Y: [[a + b for a, b in zip(r, s)] for r, s in zip(X, Y)]
    I = [[Q(i == j) for j in range(d)] for i in range(d)]; X = I
    for _ in range(k):
        S = None
        for B in A: Y = mm(mm(B, X), B); S = Y if S is None else add(S, Y)
        X = [[c / n for c in r] for r in S]
    lay = {0: I}
    for _ in range(k):
        new = {}
        for U, Z in lay.items():
            for i in range(n):
                if not U >> i & 1: Y = mm(mm(A[i], Z), A[i]); V = U | 1 << i; new[V] = add(new[V], Y) if V in new else Y
        lay = new
    S = None
    for Y in lay.values(): S = Y if S is None else add(S, Y)
    return [[c / ff(n, k) for c in r] for r in S], X
def load_wit(k):
    J = json.load(open(os.path.join(WS, "s32_witness_k%d.json" % k))); w = Wit(J["k"], J["m"], J["N"], J["z"], [Q(t) for t in J["a"]], [Q(t) for t in J["b"]], Q(J["x"]), Q(J["g"]), Q(J["eps"])); assert w.k == k and w.n == J["n"] and J["d"] == w.k + w.N; return w
def rs(v): return Q(isqrt(int(v * 4 ** 240)), 2 ** 240)
def part_A():
    say("[A] witnesses"); R = lambda s: [Q(t) for t in s.split()]
    for a in ((2, [], 3, 1, [], [], Q(1, 3), Q(2), Q(1, 5)), (3, [1], 2, 1, R("3/4"), R("2/3"), Q(1, 2), Q(5, 4), Q(1, 3)), (3, [2], 2, 0, R("5/7"), R("1"), Q(2, 5), Q(3, 2), Q(1, 2)), (4, [1, 1], 2, 0, R("3/4 1"), R("2/3 1/2"), Q(2, 3), Q(5, 4), Q(1, 2)), (5, [1, 1, 1], 1, 0, R("3/4 1 4/5"), R("2/3 1/2 1"), Q(2, 3), Q(5, 4), Q(1, 2))):
        w = Wit(*a); A = densemats(w); wo, wr = dense_avgs(A, w.k); X = ewr(w); M, c, p, q = X; D = w.K + 1; d = D + w.N; assert all(psd(B) for B in A)
        P = [[M[i][j] if max(i, j) < D else c[min(i, j)] if min(i, j) < D else p * (i == j) + q for j in range(d)] for i in range(d)]
        assert P == wr and wo[0][0] == ewo(w); r = wr[0][0]; assert top_is_phi(w, X) == psd([[(r if i == j else 0) - wr[i][j] for j in range(d)] for i in range(d)])
        say("   dense (k,n,d)=(%d,%d,%d): all entries of E_wr, <phi,E_wo phi>, positivity and the eigenvalue test agree" % (w.k, w.n, d))
    for k in (3, 4, 5, 6):
        w = load_wit(k); X = ewr(w); top = top_is_phi(w, X); gap = ewo(w) - X[0][0][0]
        say("   k=%d n=%d d=%d: ||E_wr|| = phi entry: %s;  <phi,E_wo phi> - ||E_wr|| = %.6g > 0: %s" % (k, w.n, w.k + w.N, top, float(gap), gap > 0)); assert top and gap > 0
        for ch in (dict(g=w.g * Q(23, 20)), dict(g=w.g * Q(3, 4))):
            v = load_wit(k); v.__dict__.update(ch); assert not (top_is_phi(v, ewr(v)) and ewo(v) > ewr(v)[0][0][0])
    for k in range(2, 7):                                       # members of Theorem A's family, rational square roots
        K = k - 1; n = 2 ** (3 * k * k + 2 * k + 8) + 777; N = 2 ** (3 * k * k + 2 * k + 1); f = [Q(1, 2 ** (3 * i + 2)) for i in range(1, K)]; Pi = Q(1)
        for v in f: Pi *= v
        s0 = Q(5, 2) / Pi; x2 = Q(1, K * 2 ** (3 * K + 3)) / s0; m = (n - 2 - N) // (2 * (K - 1)) if K > 1 else 0; h = [rs(rs(n * v / (8 * m))) for v in f]
        w = Wit(k, [m] * (K - 1), N, n - 2 - N - 2 * m * (K - 1), [2 * t for t in h], h, rs(x2), rs(s0 / x2 * n / N), Q(1, 2 ** (n.bit_length() + 40))); X = ewr(w); gap = ewo(w) - X[0][0][0]; F = gap / w.eps ** 2 * n * (n - 1) / 2
        assert w.n == n and top_is_phi(w, X) and gap > 0; say("   Theorem A family, k=%d, n=2^%d+777: violation exact, F = %.4f" % (k, 3 * k * k + 2 * k + 8, float(F)))

# ================= B. k = 3, every n >= 12888 =================
def usq(v): t = Q(isqrt(int(v * 10 ** 44)) + 1, 10 ** 22); assert t * t >= v; return t
def Fclosed(P, Qq, R, S, X, n, p, root):
    """s_1 = P+Q, hops^2: H = (P+Q)(P+R), repeated index G/n with G = (P+Q)(P+2Q+R)/p, jump words v = QSX(1+X); F = s1 + n^2/(n-2)(H+v-G/n) - (n-1)(H+v) - 4 - 2 m0_1"""
    H, G, v = (P + Qq) * (P + R), (P + Qq) * (P + 2 * Qq + R) / p, Qq * S * X * (1 + X); return P + Qq + Q(n * n, n - 2) * (H + v - G / n) - (n - 1) * (H + v) - 4 - 2 * root * Q(n, n - 2)
def norm_below_1(P, Qq, R, S, X, N):
    c0, c1, om = Q(1), Q(1), 1 + X
    for _ in range(3): t0, t1, c = P * c0 + Qq * c1, Qq * c0 + R * c1, S * om; c0, c1, om = t0, t1 + c * X, X * t1 + c * (X * X + (2 * X + 1) / N)
    # 1 - diag(t0,t1) - c M0 > 0;  M0 has entries X on v_1, x/sqrt(N) between v_1 and the unit vector sum e_r/sqrt(N), 1/N on R^N
    return t0 < 1 and c / N < 1 and 1 - t1 - c * X > 0 and (1 - t1 - c * X) * (1 - c / N) > c * c * X / N
def part_B():
    say("[B] k = 3, all n >= 12888")
    for m, N, z, a, b, x, g in ((1, 2, 1, Q(3, 4), Q(2, 3), Q(1, 2), Q(5, 4)), (2, 3, 1, Q(4, 5), Q(1, 2), Q(2, 3), Q(3, 2))):    # closed form against enumeration
        n = 2 + 2 * m + N + z; D = 2 + N; Bs = [[[s * t for t in v] for s in v] for v in [[a, sg * b] + [Q(0)] * N for sg in (1, -1)] for _ in range(m)]
        for r in range(N): v = [Q(0), x] + [Q(i == r) for i in range(N)]; Bs.append([[g * s * t for t in v] for s in v])
        Bs += [[[Q(0)] * D for _ in range(D)]] * z; mv = lambda B, v: [sum(s * t for s, t in zip(r, v)) for r in B]; nn = lambda v: sum(t * t for t in v); y = [Q(1)] + [Q(0)] * (D - 1); one = [mv(B, y) for B in Bs]; L = len(Bs); assert L == n - 2
        s1 = sum(map(nn, one)); al = sum(nn(mv(Bs[j], one[i])) for i in range(L) for j in range(L)); di = sum(nn(mv(Bs[j], one[i])) for i in range(L) for j in range(L) if i != j); p = Q(2 * m, n)
        F = (n - 2) * s1 / (n - 2) - (n - 1) * s1 / n + (n - 3) * di / ff(n - 2, 2) - (n - 1) * al / n ** 2 - 2 * (2 + sum(v[0] for v in one) / (n - 2)); assert F == Fclosed(p * a ** 4, p * a * a * b * b, p * b ** 4, g * g * N / n, x * x, n, p, p * a * a)
    segs = json.load(open(os.path.join(WS, "s32_k3_all_n.json"))); assert len(segs) == 2 and (segs[0]["n0"], segs[0]["n1"], segs[1]["n0"], segs[1]["n1"]) == (12888, 13288, 13289, None); Nmax = 0
    dat = lambda s: (lambda P, r, S, X, p: (P, P * r, P * r * r, S, X, p))(*(Q(s[c]) for c in ("P", "rho", "S", "X", "p")))
    P, Qq, R, S, X, p = dat(segs[0]); assert min(P, Qq, R, S, X, p) > 0; lowF = None
    def good(d, n):
        P, Qq, R, S, X, p = d; m = round(p * n / 2); N = n - 2 - 2 * m; pp = Q(2 * m, n); F = Fclosed(P, Qq, R, S, X, n, pp, usq(P * pp)); return N > 0 and norm_below_1(P, Qq, R, S, X, N) and F > 0, F, N
    for n in range(12888, 13289): o, F, N = good(dat(segs[0]), n); assert o, n; Nmax = max(Nmax, N); lowF = F if lowF is None else min(F, lowF)
    say("   n = 12888..13288: 401 sizes one by one, min F = %.3g, N <= %d" % (float(lowF), Nmax))
    P, Qq, R, S, X, p = dat(segs[1]); n1 = 13289; assert min(P, Qq, R, S, X, p) > 0
    assert (p * n1 / 2).denominator == 1; m1 = int(p * n1 / 2); N1 = n1 - 2 - 2 * m1       # GAP in step 32: 2+2 floor(pn/2)+N1 <= n was not justified; n-2floor(pn/2) is not monotone.
    bump = [n for n in range(n1, n1 + 50) if n + 1 - 2 * int(p * (n + 1) / 2) < n - 2 * int(p * n / 2)]; assert bump
    say("   n >= 13289: idle count n-2-2 floor(pn/2)-N1 is not monotone (drops after n = %d, ...), but p n1/2 = %d is an integer, so n-2floor(pn/2) >= n(1-p) >= n1(1-p) = N1+2: count >= 0 for all n" % (bump[0], m1)); assert p < 1
    assert all(2 + 2 * int(p * n / 2) + N1 <= n for n in range(n1, n1 + 20000))
    lo = p - Q(2, n1); H, v = (P + Qq) * (P + R), Qq * S * X * (1 + X); c = Q(n1, n1 - 2)                            # p' = 2m/n in (p-2/n, p]; (3n-2)/(n-2) > 3; n/(n-2) <= c
    f = P + Qq + 3 * H - c * (P + Qq) * (P + 2 * Qq + R) / lo + 3 * v - 4 - 2 * usq(P * p) * c; assert f > 0 and lo > 0 and N1 > 0 and norm_below_1(P, Qq, R, S, X, N1); Nmax = max(Nmax, N1)
    say("   n >= 13289: F >= %.5f uniformly, N = %d;  so every n >= 12888 fails, d >= 3 + %d = %d" % (float(f), N1, Nmax, 3 + Nmax)); assert 3 + Nmax == 8176 and not good(dat(segs[0]), 12700)[0]

# ================= C. certificates n = 3..77 =================
DEG = {"S0": 4, "Ak": 3, "R": 1}
def canon(w, start=None):
    d = dict(start or {}); return tuple(-1 if t == "k" else d.setdefault(t, len(d)) for t in w)
def load(n):
    C = json.load(open(os.path.join(WS, "s32_k3_cert_n%d.json" % n))); assert C["k"] == 3 and C["n"] == n and set(C["kernels"]) == set(DEG); out = {}
    den = lcm(*(Q(e[2]).denominator for L in C["kernels"].values() for e in L))
    for f, L in C["kernels"].items():
        D = out[f] = {}
        for u, v, x in L:
            assert max(len(u), len(v)) <= DEG[f] and (f == "Ak" or "k" not in u + v); x = Q(x) * den; assert x.denominator == 1
            for a, b in ((u, v), (v, u)): key = (len(a), canon(a + b)); assert D.setdefault(key, int(x)) == int(x)       # symmetric, S_n-invariant, single valued
    return out, den
def identity(K, den, n):
    """expand sum K0 u*v + sum_k K_A u* A_k v + sum K_R u*(n^3-R)v and collect coefficients of word patterns with at most n letters"""
    C = {}
    def put(w, x):
        w = canon(w)
        if len(set(w)) <= n: C[w] = C.get(w, 0) + x
    for (a, w), x in K["S0"].items(): put(w[:a][::-1] + w[a:], x)
    for (a, w), x in K["Ak"].items(): put(w[:a][::-1] + (-1,) + w[a:], x)
    for (a, w), x in K["R"].items():
        u, v = w[:a][::-1], w[a:]; put(u + v, n ** 3 * x); j = len(set(w))
        if j > n: continue
        for A in range(j + 1):
            for B in range(max(j, A + 1) + 1):
                for c in range(max(j, A + 1, B + 1) + 1): put(u + (c, B, A, A, B, c) + v, -x)
    tgt = {(): ff(n, 3) * den, (0, 1, 2, 2, 1, 0): -den}; return all(x == tgt.get(w, 0) for w, x in C.items()) and all(w in C for w in tgt)
def types(D, j, stars, k):
    """S_{N-j}-orbits of words of length <= D: letters are marks 0..j-1, stars 10, 11, .. in order of first occurrence, and k"""
    out = []
    def rec(w, s):
        out.append((tuple(w), s))
        if len(w) < D:
            for t in list(range(j)) + (["k"] if k else []): rec(w + [t], s)
            for t in range(min(s + 1, stars)): rec(w + [10 + t], max(s, t + 1))
    rec([], 0); return out
def partitions(j, top=None):
    top = top or j
    if j == 0: yield (); return
    for a in range(min(j, top), 0, -1):
        for r in partitions(j - a, a): yield (a,) + r
def young(mu):
    """c = (signed column sum)(row sum) as {permutation: integer}, and the dimension"""
    j = sum(mu); row = [i for i, a in enumerate(mu) for _ in range(a)]; col = [t for a in mu for t in range(a)]; G = list(permutations(range(j)))
    def sg(p): return (-1) ** sum(p[a] > p[b] for a in range(j) for b in range(a + 1, j))
    c = {}
    for q in G:
        if all(col[q[i]] == col[i] for i in range(j)):
            for p in G:
                if all(row[p[i]] == row[i] for i in range(j)): t = tuple(q[p[i]] for i in range(j)); c[t] = c.get(t, 0) + sg(q)
    hook = 1
    for i, a in enumerate(mu):
        for t in range(a): hook *= a - t + sum(1 for b in mu[i + 1:] if b > t)
    return c, factorial(j) // hook
_plan = {}
def plan(D, j, stars, k):
    """orbit structure under S_j and, for every partition of j, a basis of c_mu U (U = fixed vectors of S_{N-j}); independent of N once N-j >= D"""
    key = (D, j, stars, k)
    if key in _plan: return _plan[key]
    T = types(D, j, stars, k); ix = {t[0]: i for i, t in enumerate(T)}; G = list(permutations(range(j)))
    act = {g: [ix[tuple(g[t] if t != "k" and t < 10 else t for t in w)] for w, _ in T] for g in G}; seen = set(); reps = []
    for i in range(len(T)):
        if i not in seen: reps.append(i); seen |= {act[g][i] for g in G}
    blocks = []; tot = 0
    for mu in partitions(j):
        c, dim = young(mu); B = []
        for r in reps:
            ech = []
            for s in {act[g][r]: g for g in G}.values():
                v = {}
                for g, x in c.items(): t = act[g][act[s][r]]; v[t] = v.get(t, 0) + x
                v = {t: x for t, x in v.items() if x}; w = {t: Q(x) for t, x in v.items()}
                for piv, e in ech:
                    if w.get(piv): f = w[piv] / e[piv]; w = {t: y for t in {*w, *e} if (y := w.get(t, 0) - f * e.get(t, 0))}
                if w: ech.append((next(iter(w)), w)); B.append((r, v))
        blocks.append((mu, B)); tot += dim * len(B)
    assert tot == len(T)                                        # sum of dim * multiplicity: nothing of U is missing
    toact = {r: {act[g][r]: g for g in G} for r in reps}; _plan[key] = T, G, act, reps, blocks, toact; return _plan[key]
def pd_int(G):
    """prove the integer matrix G positive definite: W G W^T strictly diagonally dominant, W lower triangular with nonzero diagonal"""
    m = len(G)
    if any(G[i][i] <= 0 for i in range(m)): return False
    e = [G[i][i].bit_length() // 2 for i in range(m)]; F = [[G[i][j] / (1 << e[i] + e[j]) for j in range(m)] for i in range(m)]; L = [[0.0] * m for _ in range(m)]
    for i in range(m):
        Li = L[i]
        for j in range(i): Lj = L[j]; Li[j] = (F[i][j] - sum(map(_m, Li[:j], Lj[:j]))) / Lj[j]
        d = F[i][i] - sum(map(_m, Li[:i], Li[:i]))
        if d <= 0: return False
        Li[i] = d ** .5
    V = [[0.0] * m for _ in range(m)]                           # V = L^-1, rows
    for i in range(m):
        acc = [0.0] * m
        for t in range(i):
            f = L[i][t]
            if f: acc = [a + f * b for a, b in zip(acc, V[t])]
        V[i] = [((1.0 if c == i else 0.0) - acc[c]) / L[i][i] for c in range(m)]
    E = max(e); W = [[int(round(V[i][c] * 2.0 ** 45)) << (E - e[c]) for c in range(i + 1)] for i in range(m)]
    if any(W[i][i] == 0 for i in range(m)): return False
    WG = [[sum(map(_m, w, col)) for col in ([r[:len(w)] for r in G])] for w in W]          # G symmetric
    for i in range(m):
        h = [sum(map(_m, WG[i][:t + 1], W[t])) for t in range(m)]
        if h[i] <= sum(map(abs, h)) - abs(h[i]): return False
    return True
def positive(K, f, n):
    """K >= 0 on all words.  An S_N-invariant form on a sum of permutation modules M_a, a <= D (words with a letters), is >= 0 iff it is >= 0 on the vectors fixed by S_{N-j}, j = min(D,N):
    every irreducible constituent of M_a, a <= j, has a nonzero S_{N-j}-fixed vector (Frobenius reciprocity: M_a is a quotient of M_j).  That space splits under S_j; one block per partition of j."""
    k = f == "Ak"; N, D = n - k, DEG[f]; j = min(D, N); T, G, act, reps, blocks, toact = plan(D, j, min(D, N - j), k)
    assert sum(ff(N - j, s) for _, s in T) == sum(n ** L for L in range(D + 1)); kk = K[f]; row = {}
    for r in reps:                                              # row[r][o] = sum over x in orbit r, y in orbit o of K(x,y)
        x, s = T[r]; base = {}; px = tuple(-1 if t == "k" else base.setdefault(t, len(base)) for t in x); lx = len(x); xs = [t for t in base if t >= 10]; nb = len(base); N0 = N - j; size = ff(N0, s); out = []
        for y, s2 in T:
            tot = 0; ys = [10 + t for t in range(s2)]
            for tup in product([None] + xs, repeat=s2):         # each star of y equals a star of x or is a further letter
                us = [t for t in tup if t is not None]
                if len(set(us)) < len(us): continue
                mp = {a: base[b] for a, b in zip(ys, tup) if b is not None}; new = s2 - len(us); d = {}
                q = tuple(-1 if t == "k" else mp[t] if t in mp else base[t] if t < 10 and t in base else d.setdefault(t, nb + len(d)) for t in y); tot += ff(N0 - s, new) * kk.get((lx, px + q), 0)
            out.append(size * tot)
        row[r] = out
    if f != "R" and any(sum(v) for v in row.values()): return False, []                     # K 1 = 0 exactly
    sizes = []
    for mu, B in blocks:
        if f != "R" and mu == (j,): B = [b for b in B if T[b[0]][0] != ()]                 # the null vector 1 lies in this block and involves the empty word; remove that coordinate
        rows = []
        for r, v in B:
            acc = [0] * len(T)
            for o, c in v.items(): g = toact[r][o]; a = act[tuple(sorted(range(j), key=g.__getitem__))]; rr = row[r]; acc = [p + c * rr[i] for p, i in zip(acc, a)]   # M(g r, o') = M(r, g^-1 o')
            rows.append(acc)
        M = [[sum(c * acc[o] for o, c in v.items()) for _, v in B] for acc in rows]
        if any(M[a][b] != M[b][a] for a in range(len(M)) for b in range(a)): return False, ["asymmetric"]
        if M and not pd_int(M): return False, sizes + [(mu, len(M))]
        sizes.append(len(M))
    return True, sizes
def cert(n):
    K, den = load(n); a = identity(K, den, n); P = {f: positive(K, f, n) for f in DEG}; b = all(v[0] for v in P.values())
    bad = dict(K, S0=dict(K["S0"])); key = (1, (0, 0)); bad["S0"][key] += 1; c1 = not identity(bad, den, n); c2 = not identity(K, den, n + 1)
    neg = dict(K, S0=dict(K["S0"])); neg["S0"][(4, (0, 1, 0, 1) * 2)] -= den * 8; c3 = not positive(neg, "S0", n)[0]                              # a non-PSD kernel must be refused
    say("   n=%d: identity %s, kernels PSD %s (block sizes %s), controls rejected %s %s %s" % (n, a, b, [P[f][1] for f in DEG], c1, c2, c3)); return a and b and c1 and c2 and c3
def direct(n):
    """no symmetry reduction: the Gram matrices over all words"""
    K, den = load(n); ok = identity(K, den, n)
    for f, D in DEG.items():
        A = (["k"] if f == "Ak" else []) + list(range(n - (f == "Ak"))); W = [w for L in range(D + 1) for w in product(A, repeat=L)]; M = [[K[f].get((len(u), canon(u + v)), 0) for v in W] for u in W]
        if f != "R": ok &= not any(sum(r) for r in M); M = [r[1:] for r in M[1:]]
        ok &= pd_int(M)
        if len(M) <= 121: ok &= psd(M)                          # plain exact rational LDL^T as well
    say("   direct n=%d: all words, no symmetry, PSD %s%s" % (n, ok, " (exact LDL^T too)" if n == 3 else "")); return ok
# ---- substitution of matrices: does the certificate mean what it says?
def m2(X, Y): return (X[0]*Y[0]+X[1]*Y[2], X[0]*Y[1]+X[1]*Y[3], X[2]*Y[0]+X[3]*Y[2], X[2]*Y[1]+X[3]*Y[3])
def rpsd(): a, b, c, d = (rnd.randint(-3, 3) for _ in range(4)); return (a*a+b*b+1, a*c+b*d, a*c+b*d, c*c+d*d+1)
def sc(X, t): return tuple(t * a for a in X)
def ad(*L): return tuple(map(sum, zip(*L)))
O, I2 = (0, 0, 0, 0), (1, 0, 0, 1)
def subst(n, special):
    """2x2 integer PSD matrices, `special` of them random and different, the others equal; exact comparison of both sides"""
    K, den = load(n); A = [rpsd() for _ in range(special)]; Cm = rpsd(); reps = n - special; mat = lambda t: A[t] if t < 10 else Cm; lim = min(reps, 8)
    def summ(f, marks, stars, k):                               # sum over u, v (all words) of K(u,v) u* [k] v ; marks = concrete letters, stars = number of equal ones
        D = DEG[f]; kk = K[f]; tot = O
        for u, s in types(D, len(marks), min(D, stars), f == "Ak"):
            X = I2
            for t in u[::-1]: X = m2(X, k if t == "k" else mat(marks[t]) if t < 10 else Cm)
            if f == "Ak": X = m2(X, k)
            d0 = {}; pu = tuple(-1 if t == "k" else d0.setdefault(t, len(d0)) for t in u); w0 = ff(stars, s)
            def rec(p, d, s2, Y, L):
                nonlocal acc
                x = kk.get((len(u), pu + p), 0)
                if x: acc = ad(acc, sc(Y, x * ff(stars - s, s2 - s)))
                if L < D:
                    if f == "Ak": rec(p + (-1,), d, s2, m2(Y, k), L + 1)
                    for t in list(range(len(marks))) + [10 + q for q in range(min(s2 + 1, stars))]:
                        e = d if t in d else {**d, t: len(d)}; rec(p + (e[t],), e, s2 + (t == 10 + s2), m2(Y, mat(marks[t]) if t < 10 else Cm), L + 1)
            acc = O; rec((), d0, s, I2, 0); tot = ad(tot, sc(m2(X, acc), w0))
        return tot
    al = list(range(special)); rhs = summ("S0", al, reps, None)
    for k in al: rhs = ad(rhs, summ("Ak", [t for t in al if t != k], reps, A[k]))
    if reps: rhs = ad(rhs, sc(summ("Ak", al, reps - 1, Cm), reps))
    cls = [(A[t], 1) for t in al] + ([(Cm, reps)] if reps else []); psi = lambda X: ad(*(sc(m2(m2(B, X), B), c) for B, c in cls)); R = psi(psi(psi(I2))); Z = ad(sc(I2, n ** 3), sc(R, -1)); KR = K["R"]; r = O
    for u, cu in [(None, 1)] + list(enumerate(c for _, c in cls)):
        for v, cv in [(None, 1)] + list(enumerate(c for _, c in cls)):
            U, V = I2 if u is None else cls[u][0], I2 if v is None else cls[v][0]; base = m2(m2(U, Z), V)
            if u is None or v is None: r = ad(r, sc(base, cu * cv * KR[((u is not None) + 0, (0,) * ((u is not None) + (v is not None)))]))
            elif u != v: r = ad(r, sc(base, cu * cv * KR[(1, (0, 1))]))
            else: r = ad(r, sc(base, cu * KR[(1, (0, 0))] + cu * (cu - 1) * KR[(1, (0, 1))]))
    Dm = O
    for a, (X, c) in enumerate(cls):
        for b, (Y, d) in enumerate(cls):
            for g, (W, e) in enumerate(cls):
                q = c * (d - (b == a)) * (e - (g == a) - (g == b)); q and (Dm := ad(Dm, sc(m2(m2(m2(W, Y), m2(X, X)), m2(Y, W)), q)))
    ok = ad(rhs, r) == ad(sc(I2, ff(n, 3) * den), sc(Dm, -den)); say("   substitution n=%d (%d different random PSD matrices): both sides equal exactly: %s" % (n, special + (reps > 0), ok)); return ok
if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["cert"]: ok = all([cert(int(n)) for n in a[1:]])
    elif a[:1] == ["direct"]: ok = direct(int(a[1]))
    else:
        part_A(); part_B(); say("[C] k = 3 certificates"); ok = all([cert(n) for n in (3, 4, 5, 6, 7, 8, 20, 50, 76, 77)]) and direct(3) and all([subst(3, 3), subst(7, 3), subst(77, 2)])
    say("ALL PASS" if ok else "FAILURE"); sys.exit(0 if ok else 1)
