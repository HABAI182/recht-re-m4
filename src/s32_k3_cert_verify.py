"""Independent verifier of workspace/s32_k3_cert_n*.json (no project imports; numpy only for n <= 7).   usage: n [n ...] ; exit 0 iff all pass.
Claim: for PSD A_1..A_n (any d) with R = sum_{a,b,c} A_c A_b A_a^2 A_b A_c <= n^3 one has D = sum_{a,b,c distinct} (same word) <= (n)_3.  By homogeneity: the k = 3 inequality.
Certificate: (n)_3 - D = sum K0(u,v) u*v + sum_k K_A(u,v;k) u* A_k v + sum K_R(u,v) u*(n^3-R)v ; words of length <= 4, 3, 1; kernels invariant under S_n (K_A: under the stabiliser of k).
(1) coefficient of every word of length <= 8, one per S_n pattern;  (2) each kernel is PSD:
 n >= 8: for each r the Gram matrix of the vectors F_(w,i) f, f(x) = prod_t([x_t=2t-1]-[x_t=2t]), exact elimination; f generates all S_r-types, so by Schur's lemma this decides positivity on the
 part of the word space coming from mean-zero functions of r letters; the dimension count shows that these parts exhaust the space (needs N >= 2D).
 n <= 7: the full matrix on all words. The all-ones vector is an exact null vector of K0, K_A; the rest is shown positive definite by a floating Cholesky factorisation of M - 1e-7 with unit diagonal M
 (a completed factorisation proves M - 1e-7 + E >= 0 with |E| <= (m+2)^2 2^-52 < 1e-8 for size m <= 4700)."""
import sys, os, json, time
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial
DEG = {'S0': 4, 'Ak': 3, 'R': 1}
def ff(a, b):
    r = 1
    for i in range(b): r *= a - i
    return r
def joint(u, v):
    d = {}; return tuple(tuple('k' if x == 'k' else d.setdefault(x, len(d)) for x in w) for w in (u, v))
def load(n):
    C = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'workspace', 's32_k3_cert_n%d.json' % n))); KK = {}; assert C['k'] == 3 and C['n'] == n
    for f, L in C['kernels'].items():
        D = {}
        for u, v, x in L:
            for a, b in ((u, v), (v, u)): q = joint(a, b); assert D.setdefault(q, F(x)) == F(x); assert len(a) <= DEG[f] and len(b) <= DEG[f]
        KK[f] = D
    assert set(KK) == set(DEG); return KK
def patterns(L, marked=False):
    def rec(w, k):
        if len(w) == L: yield tuple(w); return
        for x in list(range(k + 1)) + (['k'] if marked else []): yield from rec(w + [x], k + (x == k))
    return list(rec([], 0))
def coefficient(w, n, KK):
    L = len(w); s = F(0); g = lambda f, u, v: KK[f].get(joint(u, v), 0) if len(u) <= DEG[f] and len(v) <= DEG[f] else 0
    for i in range(L + 1):
        u, v = w[:i][::-1], w[i:]; s += g('S0', u, v) + n ** 3 * g('R', u, v)
        if i < L: m = lambda z, k=w[i]: tuple('k' if x == k else x for x in z); s += g('Ak', m(u), m(w[i+1:]))
        if i + 6 <= L and w[i:i+3] == w[i+3:i+6][::-1]: s -= g('R', u, w[i+6:])
    return s
def identity(KK, n, upto=8):
    for L in range(upto + 1):
        for w in patterns(L):
            if len(set(w)) <= n and coefficient(w, n, KK) != (ff(n, 3) if L == 0 else -1 if w == (0, 1, 2, 2, 1, 0) else 0): return False
    return True
def features(D, marked, r): return [(w, len(set(w) - {'k'}), i) for L in range(D + 1) for w in patterns(L, marked) for i in permutations(range(len(set(w) - {'k'})), r)]
def fill(w, j, fixed, pool, N, tag):
    free = [s for s in range(j) if s not in fixed]
    def rec(t, m, new, mult):
        if t == len(free): yield tuple('k' if x == 'k' else m[x] for x in w), new, mult; return
        used = set(m.values())
        for x in pool:
            if x not in used: yield from rec(t + 1, {**m, free[t]: x}, new, mult)
        a = N - len(pool) - len(new)
        if a > 0: z = (tag, len(new)); yield from rec(t + 1, {**m, free[t]: z}, new + [z], mult * a)
    yield from rec(0, dict(fixed), [], 1)
def gram(K, B, r, N):
    base = [(t, s) for t in range(r) for s in (0, 1)]; right = {}; G = [[F(0)] * len(B) for _ in B]
    for a, (w, j, i) in enumerate(B):
        for x, new, mult in fill(w, j, {i[t]: (t, 0) for t in range(r)}, base, N, 'x'):
            for b in range(a, len(B)):
                w2, j2, i2 = B[b]; ky = (b, len(new))
                if ky not in right:
                    P = base + [('x', q) for q in range(len(new))]; right[ky] = [(y, (-1) ** sum(sg) * m2) for sg in product((0, 1), repeat=r) for y, _, m2 in fill(w2, j2, {i2[t]: (t, sg[t]) for t in range(r)}, P, N, 'y')]
                acc = {}
                for y, m2 in right[ky]: q = joint(x, y); acc[q] = acc.get(q, 0) + m2
                G[a][b] += mult * sum(m2 * K.get(q, 0) for q, m2 in acc.items() if m2)
    for a in range(len(B)):
        for b in range(a): G[a][b] = G[b][a]
    return G
def pd(M):
    M = [r[:] for r in M]
    for i in range(len(M)):
        d = M[i][i]
        if d <= 0: return False
        for j in range(i + 1, len(M)):
            if M[i][j]:
                q = M[i][j] / d; Mj, Mi = M[j], M[i]
                for l in range(j, len(M)): Mj[l] -= q * Mi[l]
    return True
def positive_sym(KK, n):
    for fam, D in DEG.items():
        mk = fam == 'Ak'; N = n - mk; assert N >= 2 * D; h = []
        for r in range(D + 1): h.append(ff(N, r) - sum(comb(r, q) * h[q] for q in range(r)))
        assert sum(len(features(D, mk, r)) // factorial(r) * h[r] for r in range(D + 1)) == sum(n ** L for L in range(D + 1))
        for r in range(D + 1):
            M = gram(KK[fam], features(D, mk, r), r, N)
            if r == 0 and fam != 'R':
                if any(sum(R) for R in M): return False
                M = [R[1:] for R in M[1:]]
            if not pd(M): return False
    return True
def positive_dense(KK, n):
    import numpy as np
    for fam, D in DEG.items():
        A = ['k'] + list(range(n - 1)) if fam == 'Ak' else list(range(n)); W = [w for L in range(D + 1) for w in product(A, repeat=L)]; K = KK[fam]; m = len(W)
        if fam != 'R':
            for L in range(D + 1):
                for p in patterns(L, fam == 'Ak'):
                    if len(set(p) - {'k'}) <= n - (fam == 'Ak') and sum(K.get(joint(p, v), 0) for v in W) != 0: return False
            W = W[1:]; m -= 1
        fl = {q: float(v) for q, v in K.items()}; dg = [fl[joint(u, u)] ** .5 for u in W]
        M = np.zeros((m, m))
        for a, u in enumerate(W):
            for b in range(a, m): M[a, b] = M[b, a] = fl.get(joint(u, W[b]), 0.) / (dg[a] * dg[b])
        try: np.linalg.cholesky(M - 1e-7 * np.eye(m))
        except np.linalg.LinAlgError: return False
    return True
if __name__ == '__main__':
    good = True
    for n in map(int, sys.argv[1:]):
        t0 = time.time(); KK = load(n); a = identity(KK, n); b = (positive_sym if n >= 8 else positive_dense)(KK, n); c = not identity(KK, n + 1, 4); q = next(p for p in KK['S0'] if len(p[0]) == len(p[1]) == 2)
        K2 = dict(KK, S0=dict(KK['S0'])); K2['S0'][q] += F(1, 2 ** 100); d = coefficient(q[0][::-1] + q[1], n, K2) != coefficient(q[0][::-1] + q[1], n, KK); ok = a and b and c and d; good &= ok
        print('n=%d identity %s, kernels PSD %s, controls (n+1; one entry +2^-100) rejected %s %s -> k=3 HOLDS: %s  %.0fs' % (n, a, b, c, d, ok, time.time() - t0), flush=True)
    sys.exit(0 if good else 1)
