"""Step 28: pure-Int export of the uniform m = 8 certificates and of the nine rational counterexamples.

Input : workspace/m8_p0_uniform_cert_{L,U}.json, workspace/m8_rational_witnesses.json (read only)
Output: workspace/s28_m8_int_{L,U}.json, workspace/s28_m8_int_witnesses.json, workspace/s28_m8_int_export.json (summary)

For each side, with s = n - n0 and every polynomial a list of integers, constant term first:
  kernel   P_h(u,v)(s) for the 499 (h = 0) and 2885 (h = 1) ordered orbits of pairs of words without repeated letters; true kernel = P_h/Q
  Q, R     sum of the certificate = Q * 1 + R * (sum over distinct indices), R * (n)_8 = sigma * Q * n^8
  frames   D_h * P_h(u,v) = sum_{c <= 4} F_c * sum over slots i, j and tau in S_c of X_c[i][j][tau] * g_c(u|S_i, v|S_j o tau),
           g_c(X, Y) = 0 if X_a = Y_b for some a != b, else (-1)^q 2^c (N-c-q)_(c-q), q = #{a : X_a != Y_a}, N = n - h
  blocks   X_c[i][j][tau] = sum_mu E_mu * sum_{a,b} M_mu[i f + a][j f + b] * W_mu[a][b][tau],  W_mu integers from the elements c_a of Z[S_c]
  SDD      every coefficient matrix C of M_mu in s (or after s -> s + k, plus the points s = 0..k-1) has an integer lower triangular
           T with positive diagonal and T^t C T diagonally dominant
The 24 matrices M_mu are unique, because the frame kernels are linearly independent.  No float decides anything here.
Usage: python s28_m8_int_sdd_export.py [--jobs 4]      exit code 0 iff every block and every witness is exported."""
import os
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ.setdefault(_v, "4")
import argparse, json, sys, time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial, gcd, isqrt, lcm

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WS = os.path.join(ROOT, "workspace")
N0 = {"L": 14, "U": 11}
SIGMA = {"L": 1, "U": -1}
MM, LL = 8, 4
SHAPES = {0: [()], 1: [(1,)], 2: [(2,), (1, 1)], 3: [(3,), (2, 1), (1, 1, 1)], 4: [(4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]}
name_of = lambda mu: "".join(map(str, mu)) or "0"

# ------------------------------------------------------------------ polynomials, constant term first
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p
def padd(p, q):
    if len(p) < len(q):
        p, q = q, p
    r = list(p)
    for i, a in enumerate(q):
        r[i] += a
    return trim(r)
def pmul(p, q):
    if not p or not q:
        return []
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return trim(r)
def pscale(p, c):
    return [a * c for a in p] if c else []
def pshift(p, a):
    r = []
    for c in reversed(p):
        r = padd(pmul(r, [a, 1]), [c] if c else [])
    return r
def pfall(a, k):
    """(n-a)(n-a-1)... k factors"""
    r = [1]
    for i in range(k):
        r = pmul(r, [-(a + i), 1])
    return r
def pdivlin(p, j):
    """p / (n-j), or None"""
    if not p:
        return []
    q, carry = [0] * (len(p) - 1), 0
    for i in range(len(p) - 1, 0, -1):
        carry = p[i] + carry * j
        q[i - 1] = carry
    return trim(q) if p[0] + carry * j == 0 else None
def linfac(p):
    """p = c * prod (n-j)^e_j with 0 <= j <= 12"""
    e, p = {}, trim(p)
    for j in range(13):
        while len(p) > 1:
            q = pdivlin(p, j)
            if q is None:
                break
            p, e[j] = q, e.get(j, 0) + 1
    assert len(p) == 1, "polynomial does not split"
    return p[0], e
def prodlin(e):
    r = [1]
    for j, k in e.items():
        for _ in range(k):
            r = pmul(r, [-j, 1])
    return r
def reduce_matrix(P):
    """P = c * prod (n-j)^e * P' with P' integer and without common linear factor"""
    g = 0
    for r in P:
        for p in r:
            for a in p:
                g = gcd(g, a)
    assert g
    P, e = [[[a // g for a in p] for p in r] for r in P], {}
    for j in range(13):
        while True:
            Q = [[pdivlin(p, j) for p in r] for r in P]
            if any(q is None for r in Q for q in r):
                break
            P, e[j] = Q, e.get(j, 0) + 1
    return P, g, e

# ------------------------------------------------------------------ S_c: permutations as position lists, group elements, weights
@lru_cache(None)
def perms(c):
    return list(permutations(range(c)))
comp = lambda s, t: tuple(s[x] for x in t)                                  # (s o t)(i) = s(t(i))
def inverse(s):
    r = [0] * len(s)
    for i, x in enumerate(s):
        r[x] = i
    return tuple(r)
sign = lambda s: (-1) ** sum(s[i] > s[j] for i in range(len(s)) for j in range(i + 1, len(s)))
def algebra_mul(a, b):
    r = {}
    for s, x in a.items():
        for t, y in b.items():
            k = comp(s, t)
            r[k] = r.get(k, 0) + x * y
    return {k: v for k, v in r.items() if v}
def rank_of(rows):
    rows, rk = [[Fr(x) for x in r] for r in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        k = next((i for i in range(rk, len(rows)) if rows[i][c]), None)
        if k is None:
            continue
        rows[rk], rows[k] = rows[k], rows[rk]
        for i in range(rk + 1, len(rows)):
            if rows[i][c]:
                f = rows[i][c] / rows[rk][c]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk
@lru_cache(None)
def group_elements(mu):
    """a basis of a minimal left ideal of Q[S_c] of type mu: translates of a Young symmetrizer"""
    c = sum(mu)
    rows, k = [], 0
    for x in mu:
        rows.append(list(range(k, k + x)))
        k += x
    cols = [[r[i] for r in rows if len(r) > i] for i in range(mu[0] if mu else 0)]
    keeps = lambda s, sets: all(s[x] in S for S in sets for x in S)
    R = {s: 1 for s in perms(c) if keeps(s, rows)}
    C = {s: sign(s) for s in perms(c) if keeps(s, cols)}
    e = algebra_mul(C, R)
    basis, vecs = [], []
    for g in perms(c):
        x = algebra_mul({g: 1}, e)
        v = [x.get(s, 0) for s in perms(c)]
        if rank_of(vecs + [v]) > len(vecs):
            basis.append(x)
            vecs.append(v)
    return basis
@lru_cache(None)
def weights(c):
    """W[(mu, a, b)][tau] = sum over s of c_a(s) c_b(tau o s), and the inverse of this c! x c! matrix"""
    W, keys = [], []
    for mu in SHAPES[c]:
        G = group_elements(mu)
        for a in range(len(G)):
            for b in range(len(G)):
                keys.append((mu, a, b))
                W.append([sum(x * G[b].get(comp(t, s), 0) for s, x in G[a].items()) for t in perms(c)])
    m = len(W)
    assert m == factorial(c)
    A = [[Fr(x) for x in W[i]] + [Fr(int(i == j)) for j in range(m)] for i in range(m)]
    for k in range(m):
        p = next(i for i in range(k, m) if A[i][k])
        A[k], A[p] = A[p], A[k]
        d = A[k][k]
        A[k] = [x / d for x in A[k]]
        for i in range(m):
            if i != k and A[i][k]:
                f = A[i][k]
                A[i] = [x - f * y for x, y in zip(A[i], A[k])]
    inv = [r[m:] for r in A]                                                # x = z W  <=>  z = x W^-1
    return keys, W, inv

# ------------------------------------------------------------------ word types, slots, matchings
def types(h):
    """(label string, positions of the unmarked letters)"""
    out = [([h + i for i in range(l)], list(range(l))) for l in range(LL + 1)]
    if h:
        for l in range(1, LL + 1):
            for p in range(l):
                w = [1 + i for i in range(l - 1)]
                w.insert(p, 0)
                out.append((w, [i for i in range(l) if i != p]))
    return out
def slots(h, c):
    return [(t, S) for t, (_, free) in enumerate(types(h)) for S in combinations(range(len(free)), c)]
@lru_cache(None)
def matchings(a, b):
    """partial injections [b] -> [a] as tuples, -1 = free"""
    if b == 0:
        return [()]
    return [r + (x,) for r in matchings(a, b - 1) for x in [-1] + [i for i in range(a) if i not in r]]
def submatchings(psi):
    dom = [i for i, x in enumerate(psi) if x >= 0]
    for z in range(1 << len(dom)):
        f = list(psi)
        for b, i in enumerate(dom):
            if z >> b & 1:
                f[i] = -1
        yield tuple(f), bin(z).count("1")

# ------------------------------------------------------------------ frame kernels
def gpoly(h, c, q):
    return pscale(pfall(h + c + q, c - q), (-1) ** q * 2 ** c)
def gq(c, phi, sig):
    """q for X and Y o sig when Y_i = X_phi(i); None if some X_a = (Y o sig)_b with a != b"""
    q = 0
    for a in range(c):
        y = phi[sig[a]]
        if y < 0:
            q += 1
        elif y != a:
            return None
    return q
@lru_cache(None)
def ghat(h, c):
    """Moebius transform of the frame kernel for sig = id"""
    out, I = {}, tuple(range(c))
    for psi in matchings(c, c):
        t = []
        for f, k in submatchings(psi):
            q = gq(c, f, I)
            if q is not None:
                t = padd(t, pscale(gpoly(h, c, q), (-1) ** k))
        if t:
            out[psi] = t
    return out
@lru_cache(None)
def top_inverse(h, c):
    """the top part of ghat is a class function; returns Lam and the class function Lam * inverse (polynomials in n)"""
    P, top = perms(c), {}
    for t in perms(c):
        top[t] = ghat(h, c).get(t, [])
    lam = {}
    for mu in SHAPES[c]:
        ch = character(mu)
        f, v = ch[P[0]], []
        for t in P:
            v = padd(v, pscale(top[t], ch[t]))
        assert all(x % f == 0 for x in v)
        lam[mu] = linfac([x // f for x in v])
    e, k = {}, 1
    for co, d in lam.values():
        k = lcm(k, co)
        for j, x in d.items():
            e[j] = max(e.get(j, 0), x)
    k *= factorial(c)
    inv = {}
    for t in P:
        v = []
        for mu in SHAPES[c]:
            co, d = lam[mu]
            ch = character(mu)
            v = padd(v, pscale(prodlin({j: e[j] - d.get(j, 0) for j in e}), ch[P[0]] * ch[t] * (k // co) // factorial(c)))
        inv[t] = v
    # check: convolution of top and inv is k * prod(e) times the unit
    unit = pscale(prodlin(e), k)
    for t in P:
        v = []
        for s in P:
            v = padd(v, pmul(top[s], inv[comp(inverse(s), t)]))
        assert v == (unit if t == P[0] else [])
    return k, e, inv
@lru_cache(None)
def character(mu):
    """trace of tau on the left ideal spanned by group_elements(mu)"""
    G, P = group_elements(mu), perms(sum(mu))
    f, out = len(G), {}
    vec = [[x.get(s, 0) for s in P] for x in G]
    piv = []
    for i in range(len(P)):
        if rank_of([[v[j] for v in vec] for j in piv + [i]]) > len(piv):
            piv.append(i)
        if len(piv) == f:
            break
    A = [[Fr(vec[b][i]) for b in range(f)] for i in piv]
    for t in P:
        tr = Fr(0)
        for a in range(f):
            y = algebra_mul({t: 1}, G[a])
            rhs = [Fr(y.get(P[i], 0)) for i in piv]
            tr += solve(A, rhs)[a]
        assert tr.denominator == 1
        out[t] = int(tr)
    return out
def solve(A, b):
    n = len(A)
    M = [list(r) + [x] for r, x in zip(A, b)]
    for k in range(n):
        p = next(i for i in range(k, n) if M[i][k])
        M[k], M[p] = M[p], M[k]
        for i in range(n):
            if i != k and M[i][k]:
                f = M[i][k] / M[k][k]
                M[i] = [x - f * y for x, y in zip(M[i], M[k])]
    return [M[i][n] / M[i][i] for i in range(n)]

# ------------------------------------------------------------------ certificate
def load_cert(side):
    js = json.load(open(os.path.join(WS, "m8_p0_uniform_cert_%s.json" % side), encoding="utf8"))
    assert js["m"] == MM and js["side"] == side and js["n0"] == N0[side] and js["e"][0] == 0
    e, ent = js["e"], js["kernel"]
    deg = max(max(len(k["num"]) for k in ent) - 1, sum(e))
    scale = 1
    for k in ent:
        for q in k["num"]:
            scale = lcm(scale, Fr(q).denominator)
    ker = [{}, {}]
    for k in ent:
        P = [0] * (deg + 1)
        for i, q in enumerate(k["num"]):
            P[deg - i] = int(Fr(q) * scale)
        h = {"A0": 0, "Ak": 1}[k["X"]]
        T = types(h)
        def split(w):
            lab, m = [], {}
            for x in w:
                lab.append(0 if x == "k" else m.setdefault(x, len(m)) + h)
            return next(i for i, (p, _) in enumerate(T) if p == lab), [x for x in w if x != "k"]
        (a, u), (b, v) = split(k["u"]), split(k["v"])
        for (t, x), (t2, y) in (((a, u), (b, v)), ((b, v), (a, u))):
            key = (t, t2, tuple(x.index(z) if z in x else -1 for z in y))
            assert ker[h].setdefault(key, trim(P)) == trim(P)
    den = {j: x for j, x in enumerate(e) if x}
    den[0] = deg - sum(e)
    den = {j: x for j, x in den.items() if x}
    return ker, scale, den                                                  # kernel = P / (scale * prod (n-j)^den)

def decompose(ker, h):
    """x[c][i][j][sig] polynomials with P = sum_c 1/(k_4 L_4 ... k_c L_c) sum x[c] * frame kernels; exact divisions only"""
    T = types(h)
    r = [len(f) for _, f in T]
    khat = {}
    for a in range(len(T)):
        for b in range(len(T)):
            for psi in matchings(r[a], r[b]):
                t = []
                for f, k in submatchings(psi):
                    t = padd(t, pscale(ker[a, b, f], (-1) ** k))
                khat[a, b, psi] = t
    x, mult, cst, cur, curc = {}, {}, {}, {}, 1
    for c in range(LL, -1, -1):
        k, e, inv = top_inverse(h, c)
        L = pscale(prodlin(e), k)
        sl, P = slots(h, c), perms(c)
        xc = [[None] * len(sl) for _ in sl]
        for i, (a, S) in enumerate(sl):
            for j, (b, U) in enumerate(sl):
                vals = []
                for t in P:                                                 # Y_t(m) = X_m : letter U[t(m)] of v is letter S[m] of u
                    psi = [-1] * r[b]
                    for m in range(c):
                        psi[U[t[m]]] = S[m]
                    vals.append((inverse(t), khat[a, b, tuple(psi)]))
                xc[i][j] = [[] for _ in P]
                for q, sg in enumerate(P):
                    v = []
                    for ti, p in vals:
                        if p:
                            v = padd(v, pmul(p, inv[comp(ti, sg)]))
                    xc[i][j][q] = v
        for key in khat:
            khat[key] = pmul(khat[key], L)
        gh = ghat(h, c)
        for i, (a, S) in enumerate(sl):
            for j, (b, U) in enumerate(sl):
                for q, sg in enumerate(P):
                    p = xc[i][j][q]
                    if not p:
                        continue
                    for psi, g in gh.items():                               # psi relative to Y o sig
                        full = [-1] * r[b]
                        for m in range(c):
                            if psi[m] >= 0:
                                full[U[sg[m]]] = S[psi[m]]
                        khat[a, b, tuple(full)] = padd(khat[a, b, tuple(full)], pscale(pmul(p, g), -1))
        for (a, b, psi), p in khat.items():
            assert not (sum(z >= 0 for z in psi) >= c and p), "level %d not removed" % c
        curc *= k
        for j, z in e.items():
            cur[j] = cur.get(j, 0) + z
        x[c], mult[c], cst[c] = xc, dict(cur), curc
    assert not any(khat.values())
    return x, mult, cst

# ------------------------------------------------------------------ positivity
def ldl_pd(C):
    """fraction-free test: all leading principal minors positive"""
    A, prev, n = [list(r) for r in C], 1, len(C)
    for k in range(n):
        p = A[k][k]
        if p <= 0:
            return False
        for i in range(k + 1, n):
            f, Ai, Ak = A[i][k], A[i], A[k]
            for j in range(k + 1, i + 1):
                Ai[j] = (p * Ai[j] - f * A[j][k]) // prev
            for j in range(i + 1, n):
                pass
        prev = p
    return True
def ldl(M):
    n = len(M)
    A, L, d = [[Fr(x) for x in r] for r in M], [[Fr(0)] * n for _ in range(n)], []
    for k in range(n):
        p = A[k][k]
        if p <= 0:
            return None
        d.append(p)
        L[k][k] = Fr(1)
        for i in range(k + 1, n):
            L[i][k] = A[i][k] / p
        for i in range(k + 1, n):
            if L[i][k]:
                for j in range(k + 1, i + 1):
                    A[i][j] -= L[i][k] * A[j][k]
    return d, L
def sdd_ok(C, T):
    n = len(C)
    if any(T[i][j] for i in range(n) for j in range(i + 1, n)) or any(T[i][i] <= 0 for i in range(n)):
        return False
    CT = [[sum(C[i][k] * T[k][j] for k in range(j, n)) for j in range(n)] for i in range(n)]
    B = [[sum(T[k][i] * CT[k][j] for k in range(i, n)) for j in range(n)] for i in range(n)]
    return all(2 * B[i][i] >= sum(map(abs, B[i])) for i in range(n))
def dyadic_T(C):
    """integer lower triangular T with positive diagonal and T^t C T diagonally dominant, smallest number of bits first"""
    n, g = len(C), 0
    for r in C:
        for x in r:
            g = gcd(g, x)
    C = [[x // g for x in r] for r in C]
    res = ldl([[C[n - 1 - i][n - 1 - j] for j in range(n)] for i in range(n)])
    if res is None:
        return None
    d, L = res
    B = 1 << 260                                                            # fixed point; the result is checked exactly
    Lf = [[(x.numerator * B) // x.denominator for x in r] for r in L]
    inv = [[0] * n for _ in range(n)]
    for j in range(n):
        inv[j][j] = B
        for i in range(j + 1, n):
            inv[i][j] = -sum(Lf[i][k] * inv[k][j] for k in range(j, i)) // B
    root = [isqrt((B * B * x.denominator) // x.numerator) for x in d]
    T0 = [[inv[n - 1 - j][n - 1 - i] * root[n - 1 - j] // B if j <= i else 0 for j in range(n)] for i in range(n)]
    r = [(C[i][i].bit_length() + 1) // 2 for i in range(n)]
    m = max(r)
    for bits in range(1, 40):
        T = []
        for i in range(n):
            q = B >> (r[i] + bits)
            T.append([((2 * x + q) // (2 * q)) << (m - r[i]) for x in T0[i]])
        if all(T[i][i] > 0 for i in range(n)) and sdd_ok(C, T):
            for j in range(n):                                              # a column of T may be divided by its content
                h = 0
                for i in range(n):
                    h = gcd(h, T[i][j])
                k = h & -h
                if k > 1:
                    U = [row[:] for row in T]
                    for i in range(n):
                        U[i][j] //= k
                    if sdd_ok(C, U):
                        T = U
            h = 0
            for row in T:
                for x in row:
                    h = gcd(h, x)
            return [[x // h for x in row] for row in T]
    return None
def coef_mats(P, a, e):
    S = [[pshift([0] * e + p, a) if p else [] for p in r] for r in P]
    D = max(len(p) for r in S for p in r)
    return [[[p[r] if r < len(p) else 0 for p in row] for row in S] for r in range(D)]
def expansion(P, n0):
    """multiplier n^e and number k of split points: n = n0, ..., n0+k-1 one by one and s = n - n0 - k for the tail"""
    best = None
    for k in range(0, 9):
        for e in range(0, 7):
            cost = k + e
            if best is not None and cost >= best[0]:
                break
            Cs = coef_mats(P, n0 + k, e)
            if all(ldl_pd(C) for C in reversed(Cs)) and all(ldl_pd(coef_mats(P, n0 + i, e)[0]) for i in range(k)):
                best = (cost, k, e)
                break
        if best is not None and k + 1 >= best[0]:
            break
    return best and best[1:]

bits = lambda M: max([abs(x).bit_length() for r in M for x in r] or [0])
def task_block(arg):
    side, h, c, mu, P, y = arg
    n0, t0 = N0[side], time.time()
    sub = P if y is None else [r[1:] for r in P[1:]]
    found = expansion(sub, n0)
    if found is None:
        return arg[:4], None
    k, e = found
    pieces = [("point", i, [coef_mats(sub, n0 + i, e)[0]]) for i in range(k)] + [("tail", k, coef_mats(sub, n0 + k, e))]
    out = []
    for kind, i, Cs in pieces:
        Ts = [dyadic_T(C) for C in Cs]
        if any(T is None for T in Ts):
            return arg[:4], None
        out.append({"kind": kind, "shift": i, "C_bits": max(map(bits, Cs)), "T": Ts})
    M = [[pshift([0] * e + p, n0) if p else [] for p in r] for r in P]
    return arg[:4], {"power": e, "M": M, "pieces": out, "size": len(sub), "matrices": sum(len(p["T"]) for p in out), "seconds": round(time.time() - t0, 1)}

# ------------------------------------------------------------------ one side
def prepare(arg):
    side, h = arg
    ker, scale, den = load_cert(side)
    x, mult, cst = decompose(ker[h], h)
    blocks = {}
    for c in range(LL + 1):
        sl, P = slots(h, c), perms(c)
        keys, W, inv = weights(c)
        for mu in SHAPES[c]:
            f = len(group_elements(mu))
            sel = [i for i, k in enumerate(keys) if k[0] == mu]
            q = lcm(*[inv[t][i].denominator for t in range(len(P)) for i in sel])
            m = len(sl) * f
            M = [[None] * m for _ in range(m)]
            for i in range(len(sl)):
                for j in range(len(sl)):
                    for z in sel:
                        _, a, b = keys[z]
                        v = []
                        for t in range(len(P)):
                            co = int(inv[t][z] * q)
                            if co:
                                v = padd(v, pscale(x[c][i][j][t], co))
                        M[i * f + a][j * f + b] = v
            assert all(M[i][j] == M[j][i] for i in range(m) for j in range(i))
            R, g, e = reduce_matrix(M)
            d = {j: mult[c].get(j, 0) - e.get(j, 0) for j in set(mult[c]) | set(e)}
            blocks[c, mu] = (R, Fr(g, q * cst[c]), {j: z for j, z in d.items() if z})        # M = coef * R / prod (n-j)^d
    y = None
    if side == "U" and h == 1:                                              # sum over words v of type t of n^-|v| times n^4
        y = [pmul(pfall(1, len(fr)), [0] * (LL - len(p)) + [1]) for p, fr in types(1)]
        R = blocks[0, ()][0]
        assert all(not any(v) for v in (sum_polys([pmul(R[i][j], y[j]) for j in range(len(y))]) for i in range(len(y))))
        g = min(next(i for i, a in enumerate(p) if a) for p in y)           # common power of n
        y = [p[g:] for p in y]
    return side, h, ker[h], scale, den, blocks, y
def sum_polys(L):
    r = []
    for p in L:
        r = padd(r, p)
    return r

def assemble(prep, pos):
    side, h, ker, scale, den, blocks, y = prep
    n0 = N0[side]
    dens, dd, cc = {}, {}, 1
    for key, (R, co, d) in blocks.items():
        d = dict(d)
        d[0] = d.get(0, 0) + pos[key]["power"]                              # M was multiplied by n^power
        dens[key] = d
        cc = lcm(cc, co.denominator)
        for j, z in d.items():
            dd[j] = max(dd.get(j, 0), z)
    D = pscale(prodlin(dd), cc)
    E = {key: pscale(prodlin({j: dd[j] - dens[key].get(j, 0) for j in dd}), int(blocks[key][1] * cc)) for key in blocks}
    g = 0
    for p in [D] + list(E.values()):
        for a in p:
            g = gcd(g, a)
    D, E = [a // g for a in D], {k: [a // g for a in p] for k, p in E.items()}
    levels = []
    for c in range(LL + 1):
        ef = {mu: linfac(E[c, mu]) for mu in SHAPES[c]}
        com, g = {}, 0
        for co, d in ef.values():
            g = gcd(g, co)
        for j in range(13):
            z = min(d.get(j, 0) for _, d in ef.values())
            if z:
                com[j] = z
        F = pscale(prodlin(com), g)
        el = {mu: pscale(prodlin({j: z - com.get(j, 0) for j, z in ef[mu][1].items()}), ef[mu][0] // g) for mu in SHAPES[c]}
        keys, W, _ = weights(c)
        sl, P = slots(h, c), perms(c)
        shapes, Xs = [], [[[[] for _ in P] for _ in sl] for _ in sl]
        for mu in SHAPES[c]:
            G, b = group_elements(mu), pos[c, mu]
            f, es = len(G), pshift(el[mu], n0)
            Wm = [[W[keys.index((mu, a, bb))] for bb in range(f)] for a in range(f)]
            shapes.append({"mu": name_of(mu), "f": f, "gens": [[[x, list(s)] for s, x in sorted(g_.items())] for g_ in G], "W": Wm, "E": es, "M": b["M"],
                           "pieces": b["pieces"], "size": b["size"], "power": b["power"], "y": None if (y is None or c) else [pshift(p, n0) for p in y]})
            for i in range(len(sl)):
                for j in range(len(sl)):
                    for t in range(len(P)):
                        v = []
                        for a in range(f):
                            for bb in range(f):
                                if Wm[a][bb][t]:
                                    v = padd(v, pscale(b["M"][i * f + a][j * f + bb], Wm[a][bb][t]))
                        Xs[i][j][t] = padd(Xs[i][j][t], pmul(v, es))
        T = types(h)
        levels.append({"c": c, "F": pshift(F, n0), "slots": [[T[t][0], [T[t][1][z] for z in S]] for t, S in sl], "perms": [list(p) for p in P], "shapes": shapes, "X": Xs})
    T = types(h)
    rows = []
    for (a, b, phi), p in sorted(ker.items()):
        (pu, fu), (pv, fv) = T[a], T[b]
        lab, nxt, w = {fv[i]: pu[fu[z]] for i, z in enumerate(phi) if z >= 0}, h + len(fu), []
        for i in range(len(pv)):
            if h and pv[i] == 0:
                w.append(0)
            elif i in lab:
                w.append(lab[i])
            else:
                w.append(nxt)
                nxt += 1
        rows.append([pu, w, pshift(p, n0)])
    return {"D": pshift(D, n0), "levels": levels, "kernel": rows}

# ------------------------------------------------------------------ witnesses
def witness(kind, w):
    """A_j = I - be P + be n z z^t + ka (1 z^t + z 1^t) on R^n (P = I - J/n, z = e_j - 1/n); the upper ones also have the pair space with
    identity and e (T_j + T_j^t), T_j e_l = component of e_{jl} in S^(n-2,2).  Everything times c."""
    n, be, ka, ep = w["n"], Fr(w["beta"]), Fr(w["kappa"]), Fr(w["e"])
    p = 1 - be * (1 - Fr(1, n)) + be * n * (1 - Fr(1, n)) ** 2 + 2 * ka * (1 - Fr(1, n))
    q = 1 - be * (1 - Fr(1, n)) + be / n - 2 * ka / n
    r = be / n - be * (1 - Fr(1, n)) + ka * (1 - Fr(2, n))
    s = 2 * (be - ka) / n
    w0 = ep * Fr(2, (n - 1) * (n - 2))
    w1 = w0 - ep * Fr(1, n - 2)
    w2 = w1 - ep * Fr(1, n - 2) + ep
    vals = [p, q, r, s] + ([w0, w1, w2] if kind == "upper" else [])
    c = lcm(*[x.denominator for x in vals])
    out = {"kind": kind, "n": n, "d": w["d"], "c": c}
    out.update(zip("pqrs", (int(x * c) for x in vals)))
    pairs = list(combinations(range(n), 2)) if kind == "upper" else []
    W = [int(x * c) for x in vals[4:]]
    if pairs:
        out["w"] = W
    out["pairs"] = [list(x) for x in pairs]
    def mat(j):
        M = [[(out["p"] if a == j else out["q"]) if a == b else out["r"] if j in (a, b) else out["s"] for b in range(n)] for a in range(n)]
        if not pairs:
            return M
        def e(l, pr):
            return 0 if l == j else W[2] if set(pr) == {j, l} else W[1] if (j in pr or l in pr) else W[0]
        B = [[e(l, pr) for l in range(n)] for pr in pairs]
        return [M[a] + [B[z][a] for z in range(len(pairs))] for a in range(n)] + [B[z] + [c if z == y else 0 for y in range(len(pairs))] for z in range(len(pairs))]
    d = n + len(pairs)
    assert d == w["d"]
    vec = [1] * n + [0] * len(pairs)
    chain = [vec]
    for j in reversed(range(MM)):
        vec = [sum(x * y for x, y in zip(row, vec)) for row in mat(j)]
        chain.append(vec)
    chain.reverse()                                                         # chain[i] = A_i ... A_7 u
    total = sum(chain[0][:n])
    bound = n * c ** MM
    assert Fr(total, bound) == Fr(w["value"]) and (total < -bound if kind == "lower" else total > bound)
    if pairs:                                                               # c * M - W^t W on R^n is again of the four-value type
        W2, W1, W0 = W[2], W[1], W[0]
        g = {"p": c * out["p"], "r": c * out["r"],
             "q": c * out["q"] - (W2 ** 2 + 2 * (n - 2) * W1 ** 2 + comb(n - 2, 2) * W0 ** 2),
             "s": c * out["s"] - (2 * W2 * W1 + W1 ** 2 + (n - 3) * W1 ** 2 + 2 * (n - 3) * W1 * W0 + comb(n - 3, 2) * W0 ** 2)}
        out["schur"] = [g[x] for x in "pqrs"]
        P, Q, R, S = out["schur"]
    else:
        P, Q, R, S = (out[x] for x in "pqrs")
    out["psd_margin"] = [P, Q - S, P * (Q - S + (n - 1) * S) - (n - 1) * R * R]      # > 0, >= 0, >= 0
    assert P > 0 and Q >= S and out["psd_margin"][2] >= 0
    if kind == "upper":
        full = [[0] * n for _ in range(n)]
        out["chain"] = [[v[:n], [[0 if a == b else v[n + pairs.index((min(a, b), max(a, b)))] for b in range(n)] for a in range(n)]] for v in chain]
    else:
        out["chain"] = chain
    out["total"], out["bound"], out["margin"] = total, bound, (-total if kind == "lower" else total) - bound
    out["value"] = w["value"]
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    t0, ok, summary = time.time(), True, {"sides": {}}
    js = json.load(open(os.path.join(WS, "m8_rational_witnesses.json"), encoding="utf8"))
    wit = [witness(k, w) for k in ("lower", "upper") for w in js[k]]
    json.dump(wit, open(os.path.join(WS, "s28_m8_int_witnesses.json"), "w"))
    big = lambda z: max(big(x) for x in z) if isinstance(z, list) and z else abs(z).bit_length() if isinstance(z, int) else 0
    summary["witnesses"] = [{k: w[k] for k in ("kind", "n", "d", "c", "p", "q", "r", "s", "value")} | {"w": w.get("w"), "schur": w.get("schur"), "chain_bits": big(w["chain"]),
                             "margin_positive": w["margin"] > 0, "psd_margin": w["psd_margin"]} for w in wit]
    for w in summary["witnesses"]:
        print("witness", w, flush=True)
    with ProcessPoolExecutor(a.jobs) as ex:
        preps = {(p[0], p[1]): p for p in ex.map(prepare, [(sd, h) for sd in "LU" for h in (0, 1)])}
        print("decomposed, %.1f s" % (time.time() - t0), flush=True)
        jobs = [(sd, h, c, mu, B[0], preps[sd, h][6] if c == 0 else None) for (sd, h) in preps for (c, mu), B in preps[sd, h][5].items()]
        jobs.sort(key=lambda z: -len(z[4]))
        pos = {}
        for key, r in ex.map(task_block, jobs):
            sd, h, c, mu = key
            if r is None:
                print("FAIL block", key, flush=True)
                ok = False
                continue
            pos.setdefault((sd, h), {})[c, mu] = r
            print(sd, "h=%d" % h, name_of(mu), {k: r[k] for k in ("size", "power", "matrices", "seconds")}, "C_bits", max(p["C_bits"] for p in r["pieces"]),
                  "T_bits", max(bits(T) for p in r["pieces"] for T in p["T"]), "pieces", [(p["kind"], p["shift"], len(p["T"])) for p in r["pieces"]], flush=True)
    if not ok:
        return 1
    for sd in "LU":
        ker, scale, den = load_cert(sd)
        Qn = pscale(prodlin(den), scale)
        num = pmul(Qn, [0] * MM + [1])
        for j in range(MM):
            num = pdivlin(num, j)
            assert num is not None
        n0 = N0[sd]
        out = {"m": MM, "L": LL, "side": sd, "sigma": SIGMA[sd], "n0": n0, "Q": pshift(Qn, n0), "R": pshift(pscale(num, SIGMA[sd]), n0),
               "h": [assemble(preps[sd, h], pos[sd, h]) for h in (0, 1)]}
        json.dump(out, open(os.path.join(WS, "s28_m8_int_%s.json" % sd), "w"), separators=(",", ":"))
        blk = {}
        for h in (0, 1):
            for lv in out["h"][h]["levels"]:
                for S in lv["shapes"]:
                    blk["%s_%s" % ("A0" if h == 0 else "Ak", S["mu"])] = {
                        "size": S["size"], "features": len(S["M"]), "power": S["power"], "singular": S["y"] is not None, "pieces": [[p["kind"], p["shift"], len(p["T"])] for p in S["pieces"]],
                        "C_bits": max(p["C_bits"] for p in S["pieces"]), "T_bits": max(bits(T) for p in S["pieces"] for T in p["T"])}
        summary["sides"][sd] = {
            "n0": n0, "blocks": blk, "coefficient_matrices": sum(p[2] for b in blk.values() for p in b["pieces"]), "max_block": max(b["size"] for b in blk.values()),
            "max_C_bits": max(b["C_bits"] for b in blk.values()), "max_T_bits": max(b["T_bits"] for b in blk.values()),
            "K_bits": big([k[2] for h in (0, 1) for k in out["h"][h]["kernel"]]), "X_bits": big([lv["X"] for h in (0, 1) for lv in out["h"][h]["levels"]]),
            "M_bits": big([S["M"] for h in (0, 1) for lv in out["h"][h]["levels"] for S in lv["shapes"]]), "QR_bits": big([out["Q"], out["R"]]),
            "DEF_bits": big([[out["h"][h]["D"]] + [lv["F"] for lv in out["h"][h]["levels"]] + [S["E"] for lv in out["h"][h]["levels"] for S in lv["shapes"]] for h in (0, 1)]),
            "D_degree": [len(out["h"][h]["D"]) - 1 for h in (0, 1)], "orbits": [len(out["h"][h]["kernel"]) for h in (0, 1)],
            "X_degree": [max(len(p) for lv in out["h"][h]["levels"] for r in lv["X"] for e in r for p in e) - 1 for h in (0, 1)]}
        print(sd, {k: v for k, v in summary["sides"][sd].items() if k != "blocks"}, flush=True)
    summary["seconds"] = round(time.time() - t0, 1)
    summary["files"] = ["s28_m8_int_L.json", "s28_m8_int_U.json", "s28_m8_int_witnesses.json"]
    json.dump(summary, open(os.path.join(WS, "s28_m8_int_export.json"), "w"), indent=1)
    print("EXPORT OK, %.1f s" % (time.time() - t0), flush=True)
    return 0
if __name__ == "__main__":
    sys.exit(main())
