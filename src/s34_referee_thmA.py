"""Hostile referee of step 32, Theorem A (every k >= 2, every n >= 2^(3k^2+2k+8), d >= 2^(3k^2+2k+1)+k).
Standard library only, no project import.  Every comparison is exact (Fraction / int).
 [1] second-order formula against dense brute force, matrices polynomial in eps, for the family AND for unstructured PSD matrices
 [2] the matrix Phi^j(I) on V, all entries, against dense averages (cross terms v_{K-1} - e_r included)
 [3] weight inequality and matrix counts
 [4] every estimate for k = 2..20
 [5] the finitely many constants that give all k at once; the slip in the 3.33 K estimate and its repair"""
import random
from fractions import Fraction as Q
from math import comb, isqrt
rnd = random.Random(34)
def say(*a): print(*a, flush=True)
def prod(l):
    r = Q(1)
    for v in l: r *= v
    return r
def dot(u, v): return sum((a * b for a, b in zip(u, v) if a and b), Q(0))
def outer(v, c=1): return [[c * a * b for b in v] for a in v]
def madd(X, Y): return [[a + b for a, b in zip(r, s)] for r, s in zip(X, Y)]
def mmul(X, Y): C = list(zip(*Y)); return [[dot(r, c) for c in C] for r in X]
def mv(X, v): return [dot(r, v) for r in X]
def ff(a, r):
    p = 1
    for i in range(r): p *= a - i
    return p

# ---------- [1] ----------
def padd(p, q): return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))]
def pmul(p, q):
    r = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q): r[i + j] += a * b
    return r
def full(Bs, y):
    """dense matrices on R phi + V, entries are polynomials in eps (coefficient lists); first two are the probes"""
    D = len(y); out = []
    for s in (1, -1):
        w = [[Q(1)]] + [[Q(0), s * c] for c in y]; out.append([[pmul(a, b) for b in w] for a in w])
    for B in Bs: out.append([[[Q(1)] if i == j == 0 else [Q(0)] if i == 0 or j == 0 else [B[i-1][j-1]] for j in range(D + 1)] for i in range(D + 1)])
    return out
def pmv(M, v):
    out = []
    for r in M:
        acc = [Q(0)]
        for a, b in zip(r, v):
            if any(a) and any(b): acc = padd(acc, pmul(a, b))
        out.append(acc)
    return out
def phi_entry(Ms, k, distinct):
    """<phi, E phi> as a polynomial in eps, by enumerating every index word"""
    n, D = len(Ms), len(Ms[0]); tot = [[Q(0)]]
    def rec(v, left, used):
        if left == 0:
            for c in v: tot[0] = padd(tot[0], pmul(c, c))
            return
        for i in range(n):
            if not (distinct and i in used): rec(pmv(Ms[i], v), left - 1, used | {i} if distinct else used)
    rec([[Q(1)]] + [[Q(0)]] * (D - 1), k, frozenset()); den = ff(n, k) if distinct else n ** k; return [c / den for c in tot[0]]
def averages(Bs, y, K):
    """s_r over all n^r words (two probes have B = 0), s0_r and m0_r over injective words of non-probes; plain enumeration"""
    n = len(Bs) + 2; s, s0, m0 = ([Q(0)] * (K + 1) for _ in range(3))
    def rec(v, r, used, inj):
        q = dot(v, v); s[r] += q
        if inj: s0[r] += q; m0[r] += dot(y, v)
        if r < K:
            for i, B in enumerate(Bs):
                w = mv(B, v)
                if any(w): rec(w, r + 1, used | {i}, inj and i not in used)
    rec(y, 0, frozenset(), True)
    return [s[r] / n ** r for r in range(K + 1)], [s0[r] / ff(n - 2, r) for r in range(K + 1)], [m0[r] / ff(n - 2, r) for r in range(K + 1)]
def F_formula(n, K, s, s0, m0): return sum((n - 1 - r) * s0[r] - (n - 1) * s[r] for r in range(K + 1)) - 2 * sum((K - r) * m0[r] for r in range(K))
def family(K, m, N, idle, h, beta, x):
    """B-parts (on V = chain + R^N) of the non-probe matrices"""
    D = K + N; Bs = []
    for i in range(1, K):
        for sg in (1, -1):
            w = [Q(0)] * D; w[i-1] = Q(2); w[i] = Q(sg); Bs += [outer(w, h[i-1])] * m
    for r in range(N): v = [Q(0)] * D; v[K-1] = x; v[K + r] = Q(1); Bs.append(outer(v, beta))
    return Bs + [[[Q(0)] * D for _ in range(D)]] * idle
FAM = {(2, 8): (1, 0, 4, 2), (3, 10): (2, 2, 3, 1), (4, 10): (3, 1, 3, 1)}
def fam_args(K, m, N, idle): return K, m, N, idle, [Q(2 + i, 5 + i) for i in range(K - 1)], Q(7, 4), Q(2, 3)
say("[1] second-order coefficient, dense enumeration of all words")
for (k, n), (K, m, N, idle) in FAM.items():
    D = K + N; y = [Q(1)] + [Q(0)] * (D - 1); Bs = family(*fam_args(K, m, N, idle)); assert len(Bs) + 2 == n and K == k - 1
    wo, wr = phi_entry(full(Bs, y), k, True), phi_entry(full(Bs, y), k, False); F = F_formula(n, K, *averages(Bs, y, K))
    assert wo[0] == wr[0] == 1 and wo[1] == wr[1] == 0 and wo[2] - wr[2] == Q(2, n * (n - 1)) * F
    s, s0, m0 = averages(Bs, y, K); assert wo[2] - wr[2] != Q(2, n * (n - 1)) * (F + sum((K - r) * m0[r] for r in range(K)))   # control: factor 1 for 2
    say("   family (k,n)=(%d,%d), d=%d: eps^2 coefficient = 2F/(n(n-1)) exactly, F = %s = %.6f" % (k, n, D + 1, F if len(str(F)) < 40 else "...", float(F)))
for k, n, D in ((2, 6, 3), (3, 6, 3), (4, 7, 2), (5, 7, 2)):     # unstructured: random PSD, random y; probes, nothing symmetric
    Bs = []
    for _ in range(n - 2):
        G = [[Q(rnd.randint(-3, 3), rnd.randint(2, 5)) for _ in range(D)] for _ in range(D)]; Bs.append(mmul(G, [list(c) for c in zip(*G)]))
    y = [Q(rnd.randint(-4, 4), 3) for _ in range(D)]; wo, wr = phi_entry(full(Bs, y), k, True), phi_entry(full(Bs, y), k, False)
    assert wo[2] - wr[2] == Q(2, n * (n - 1)) * F_formula(n, k - 1, *averages(Bs, y, k - 1)); say("   random PSD matrices (k,n)=(%d,%d): identity exact" % (k, n))

# ---------- [2] ----------
def T_apply(f, v):
    K = len(v); return [(f[i] * v[i-1] if i else 0) + (f[i] / 4 + 4 * f[i+1]) * v[i] + (f[i+1] * v[i+1] if i < K - 1 else 0) for i in range(K)]
say("[2] Phi^j(I) on V against dense averages")
for K, m, N, idle in ((1, 0, 4, 2), (2, 2, 3, 1), (3, 1, 3, 1), (4, 2, 2, 3)):
    a = fam_args(K, m, N, idle); Bs = family(*a); h, beta, x = a[4:]; n = len(Bs) + 2; D = K + N; f = [Q(0)] + [8 * m * v * v / n for v in h] + [Q(0)]; S = beta ** 2 * N / n
    X = [[Q(i == j) for j in range(D)] for i in range(D)]; chi, om = [Q(1)] * K, 1 + x * x; hist = []
    for j in range(1, K + 2):
        Z = [[Q(0)] * D for _ in range(D)]
        for B in Bs: Z = madd(Z, mmul(mmul(B, X), B))
        X = [[c / n for c in r] for r in Z]; t = T_apply(f, chi); c = S * om
        P = [[Q(0)] * D for _ in range(D)]
        for i in range(K): P[i][i] = t[i]
        P[K-1][K-1] += c * x * x
        for r in range(N): P[K-1][K+r] = P[K+r][K-1] = c * x / N; P[K+r][K+r] = c / N
        assert P == X, (K, j); hist.append(om)
        chi = [X[i][i] for i in range(K)]; v = [Q(0)] * D; v[K-1] = x; v[K] = Q(1); om = dot(v, mv(X, v)); assert om == x * x * t[K-1] + c * (x ** 4 + (2 * x * x + 1) / N)
    z = [[Q(0)] * (K - 1) + [Q(1)]]; one = [Q(1)] * K
    for j in range(K + 1): z.append(T_apply(f, z[-1])); one = T_apply(f, one)
    assert chi == [one[i] + S * x * x * sum(hist[l] * z[K - l][i] for l in range(K + 1)) for i in range(K)]     # chi_k formula of step 4
    s = averages(Bs, [Q(1)] + [Q(0)] * (D - 1), K); target = prod(f[1:K]) * S * x * x * (1 + x * x)
    y = [Q(1)] + [Q(0)] * (D - 1); acc = Q(0)               # words that end in a jump: none shorter than K, those of length K have distinct indices
    def rec(v, r, w):
        global acc
        for i, B in enumerate(Bs):
            u = mv(B, v)
            if any(u):
                jump = i >= 2 * m * (K - 1)
                if jump: assert r + 1 == K and len(set(w + (i,))) == K; acc += dot(u, u)
                if r + 1 < K: rec(u, r + 1, w + (i,))
    rec(y, 0, ()); assert acc / n ** K == target
    say("   K=%d n=%d: equal in all %d entries for j=1..%d (chain-e_r cross entries c x/N present, chain block diagonal); jump words contribute f_1..f_{K-1} s0 (1+x^2)" % (K, n, D * D, K + 1))
# norm of M0 = (1/N) sum (x v+e_r)(x v+e_r)^T is x^2+1/N: its nonzero spectrum is that of the Gram matrix (x^2 J + I)/N.

# ---------- [3] ----------
say("[3] weights and counts")
for r in range(0, 40):
    for n in list(range(r + 2, r + 60)) + [10 ** 6, 2 ** 200]:
        w = Q((n - 1 - r) * n ** r, ff(n - 2, r)) if ff(n - 2, r) else None
        if w is not None: assert w >= n - 1 + Q(r * (r + 1), 2) >= n - 1 + Q(r * (r + 1), 2) * (1 - Q(r + 3, n)); assert r > 1 or w == n - 1 + r
say("   (n-1-r) n^r/(n-2)_r >= n-1+r(r+1)/2 : checked r<40; proof: for r>=1 the left side is n prod_{i=2..r} n/(n-i) >= n (1 + sum i/n). Equality at r = 0, 1. Stronger than the claim.")
def shape(k): K = k - 1; return K, 2 ** (3 * k * k + 2 * k + 1), 2 ** (3 * k * k + 2 * k + 8)
for k in range(2, 21):
    K, N, n0 = shape(k)
    for n in list(range(n0, n0 + 2 * K + 5)) + [n0 + rnd.randrange(n0) for _ in range(20)] + [n0 ** 2 + 1]:
        if K == 1: assert 2 + N <= n; continue
        m = (n - 2 - N) // (2 * (K - 1)); assert m >= 1 and 2 + 2 * m * (K - 1) + N <= n and Q(n, 2 * m) <= Q(101, 100) * (K - 1)
    assert n0 - 2 - N - 2 * K >= Q(100, 101) * n0                 # linear in n with slope 1 > 100/101, so it holds for all n >= n0
    assert Q(n0 ** K, ff(n0 - 2, K)) <= Q(101, 100) ** 2           # decreasing in n
say("   m = floor((n-2-N)/(2(K-1))) >= 1, total <= n, n/(2m) <= 1.01(K-1), n^r/(n-2)_r <= 1.01^2 for all n >= n0, k = 2..20; K = 1 uses no hops")

# ---------- [4] ----------
say("[4] all estimates, exact, k = 2..20")
rho = Q(5, 32); L = Q(5, 2); sqU = Q(isqrt(5 * 10 ** 40 // 32) + 1, 10 ** 20); assert sqU ** 2 >= rho
def params(k):
    K, N, n0 = shape(k); f = [Q(0)] + [Q(1, 2 ** (3 * i + 2)) for i in range(1, K)] + [Q(0)]; Pi = prod(f[1:K]); s0 = L / Pi; eta = Q(1, K * 2 ** (3 * K + 3)); x2 = eta / s0
    return K, N, n0, f, Pi, s0, eta, x2, s0 / x2, Q(1, 2 ** (3 * K - 1))
for k in range(2, 21):
    K, N, n0, f, Pi, s0, eta, x2, S, fs = params(k)
    z = [Q(0)] * (K - 1) + [Q(1)]; Z = [z]
    for j in range(1, K):
        z = T_apply(f, z); Z.append(z); pj = prod(f[K-j:K]); assert all(v <= pj for v in z) and z[K-1-j] == pj and not any(z[:K-1-j])
    assert all(v <= rho for v in T_apply(f, [Q(1)] * K))
    assert S * x2 ** 2 == eta == fs / (16 * K) and S * (2 * x2 + 1) / N <= fs / (16 * K)
    chi, om = [Q(1)] * K, 1 + x2; worst = Q(0)
    for j in range(1, k + 1):
        t = T_apply(f, chi); c = S * om; chi = t[:]; chi[K-1] += c * x2; om = x2 * t[K-1] + c * (x2 ** 2 + (2 * x2 + 1) / N)
        if j <= K: b = fs * prod(f[1:j]) / (4 * K); assert om <= b; worst = max(worst, om / b)
    norm = max(t) + c * (x2 + Q(1, N)); bound = rho ** k + (rho if K > 1 else 0) * L * (1 + x2) + L * fs / 4 + L * fs / (4 * K) + S * fs * Pi / (4 * K) / N; assert norm <= bound < Q(3, 4)
    rep = Q(0) if K == 1 else Q(625, 16) * Q(101, 100) * (K - 1) * sum(v * v for v in f) * sum(comb(r, 2) * rho ** (r - 2) for r in range(2, K + 1)); assert rep <= Q(7, 100) * (K - 1)
    mid = 2 * (K + Q(101, 100) * sum((K - r) * sqU ** r for r in range(1, K))); assert mid <= Q(333, 100) * K
    low = Q(K * (K + 1), 2) * L - rep - mid; assert low > 0
    say("   k=%2d: norm on V %.4f <= %.4f < 3/4, om_l/bound <= %.3f, Rep <= %.4f, 2 sum(K-r)|m0_r| <= %.3f, F >= %.3f" % (k, norm, bound, worst, rep, mid, low))
# Rep and m0 estimates on true data of the family (small sizes, exact sums): the inequalities used are valid for any hop vectors
for K, m, N, idle in ((3, 1, 2, 1), (4, 1, 2, 0), (4, 2, 1, 0)):
    a = fam_args(K, m, N, idle); Bs = family(*a); n = len(Bs) + 2; D = K + N; h = a[4]; hop = Bs[:2 * m * (K - 1)]; y = [Q(1)] + [Q(0)] * (D - 1); f = [Q(0)] + [8 * m * v * v / n for v in h] + [Q(0)]
    R = max(T_apply(f, [Q(1)] * K)); s, s0, m0 = averages(Bs, y, K); rep = [Q(0)] * (K + 1)
    def rp(v, r, used, inj):
        if not inj: rep[r] += dot(v, v)
        if r < K:
            for i, B in enumerate(Bs):
                w = mv(B, v)
                if any(w): rp(w, r + 1, used | {i}, inj and i not in used)
    rp(y, 0, frozenset(), True)
    for r in range(K + 1): assert (n - 1) * rep[r] / n ** r <= Q(625, 16) * Q(n, 2 * m) * sum(v * v for v in f) * comb(r, 2) * R ** max(r - 2, 0)
    for r in range(K): assert m0[r] ** 2 <= s0[r] <= R ** r * Q(n ** r, ff(n - 2, r))
    lhs = F_formula(n, K, s, s0, m0); assert lhs >= sum(Q(r * (r + 1), 2) * (s[r] - rep[r] / n ** r) - (n - 1) * rep[r] / n ** r for r in range(K + 1)) - 2 * sum((K - r) * m0[r] for r in range(K))
say("   Rep, Cauchy-Schwarz and lower-bound inequalities also hold on enumerated small members")

# ---------- [5] ----------
say("[5] all k at once")
assert 5 * Q(1, 32) == rho and Q(1, 4) + Q(5, 8) == Q(7, 8) and Q(5, 4) + Q(5, 8) == Q(15, 8) <= 8        # step 3, f_{i+1} = f_i/8
# S(2x^2+1)/N <= f*/(16K) <=> 100 K^2 (1+2x^2) <= 2^(K+8);  x^2 <= 2^-6/2.5
for k in range(2, 21): K, N, n0, f, Pi, s0, eta, x2, S, fs = params(k); assert S * 16 * K / fs / N == Q(100 * K * K, 2 ** (K + 8)) and x2 <= Q(1, 160)
g = lambda K: Q(100 * K * K, 2 ** (K + 8)) * (1 + Q(2, 160)); assert all(g(K) <= 1 for K in range(1, 5)) and all(Q((K + 1) ** 2, 2 * K * K) <= 1 for K in (3, 4)); say("   100 K^2 (1+2x^2) <= 2^(K+8): K=1..4 directly, then ratio ((K+1)/K)^2/2 < 1 for K >= 3")
# induction om_l <= f* f_1..f_{l-1}/(4K): sum of the fractions of the target
x2 = Q(1, 160); one = Q(1, 2) * (1 + x2) + rho / 10; two = Q(1, 2) + rho / 10 + (1 + x2) / 4 + Q(1, 16); assert one < 1 and two < 1; say("   induction for om_l: l=1 uses %.3f, l>=2 uses at most %.3f of the target" % (one, two))
nk = rho ** 3 + rho * L * (1 + x2) + L * Q(1, 32) / 4 + L * Q(1, 32) / 8 + Q(1, 100); assert nk < Q(3, 4) and L * Q(1, 4) / 4 * 2 + Q(1, 16) < Q(3, 4); say("   norm on V: K>=2 <= %.4f, K=1 <= %.4f" % (nk, L / 8 + Q(1, 16)))
# c/N = S om_K/N <= (f*/(16K)) om_K <= f*^2/(64 K^2): below 1/100 (K>=2) and below 1/16 (K=1)
assert Q(1, 32) ** 2 / 256 < Q(1, 100) and Q(1, 16) / 64 < Q(1, 16)
repc = Q(625, 16) * Q(101, 100) * Q(1, 1024) * Q(64, 63) / (1 - rho) ** 3; assert repc <= Q(7, 100); say("   Rep <= %.5f (K-1) <= 0.07 (K-1) for every K" % repc)
geo = sqU / (1 - sqU); literal = 2 * Q(101, 100) * (1 + geo); fixed = 2 * (1 + Q(101, 100) * geo); assert literal > Q(333, 100) >= fixed
bad = next(K for K in range(2, 5000) if 2 * Q(101, 100) * ((K - sqU * K) / (1 - sqU) ** 2 - (sqU - 0) / (1 - sqU) ** 2) > Q(333, 100) * K)
chk = lambda K: 2.02 * sum((K - r) * float(sqU) ** r for r in range(K)) - 3.33 * K
say("   SLIP: |m0_r| <= 1.01 (5/32)^(r/2) for all r gives only %.5f K; as stated the bound 3.33 K does not follow for K >= %d (check: excess %.4f at K=%d, %.4f at K=%d)" % (literal, bad, chk(bad), bad, chk(bad - 1), bad - 1)); assert chk(bad) > 0 > chk(bad - 1)
say("   REPAIR: m0_0 = 1 exactly, hence %.5f K <= 3.33 K for every K" % fixed)
assert Q(3, 2) * L > Q(333, 100) + Q(7, 100) and Q(3, 2) * L > literal + repc and L > 2; say("   F/K >= (K+1)/2 * 2.5 - 3.40 >= %.3f for K >= 2;  F >= 0.5 for K = 1" % (Q(3, 2) * L - Q(34, 10)))
say("ALL PASS")
