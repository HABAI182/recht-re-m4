"""Second hostile referee for m = 7 (n_0^- = 11, n_0^+ = 9).  Standalone: stdlib + numpy.  No project module is imported.

Method (differs from round 1, which used polytabloids):
  identity   PUSH form: every kernel entry is expanded in the free algebra and sent to the word patterns it produces.
  blocks     trace of the kernel against the Young projector e_lambda = dim/N! sum chi_lambda(g) g on injections [N]_c.
             chi_lambda is a character polynomial (checked by Murnaghan-Nakayama on S_8, S_9, S_10); its coset averages are
             computed symbolically in N (checked by enumeration of the cosets in S_8, S_9, S_10).
  positivity polynomial matrices in n, common factors n-j cancelled, times n^e, expanded in s = n - n0; for EVERY coefficient matrix
             exact LDL^T over Fraction, and an exact integer lower-triangular T with T^t C T strictly diagonally dominant.
  frames     N_lambda of equation (*) solved exactly over Q(n), (*) checked on all ordered orbits, inertia compared with M_lambda.
Usage: python m7_referee_r2_verify.py [--jobs J] [--out details.json].  Exit code 0 iff every check passes."""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import sys, json, time, argparse
from fractions import Fraction as Fr
from itertools import permutations, combinations, product
from math import gcd, lcm, isqrt, factorial, comb
from concurrent.futures import ProcessPoolExecutor
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WS = os.path.join(ROOT, "workspace")
EXPECTED = 319
CERTS = {"L7": "m7_uniform_cert_L.json", "U7": "m7_uniform_cert_U.json", "L6": "m6_uniform_cert_L.json", "U6": "m6_uniform_cert_U.json"}

# ---------------------------------------------------------------- polynomials in n: lists of int/Fraction, low degree first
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
def peval(p, x):
    r = 0
    for a in reversed(p):
        r = r * x + a
    return r
def pfall(a, k):
    """(n-a)(n-a-1)...(n-a-k+1)"""
    r = [1]
    for i in range(k):
        r = pmul(r, [-(a + i), 1])
    return r
def ppow(j, e):
    r = [1]
    for _ in range(e):
        r = pmul(r, [-j, 1])
    return r
def pdivlin(p, j):
    """exact division by (n-j); None if not divisible"""
    if not p:
        return []
    q, carry = [0] * (len(p) - 1), 0
    for i in range(len(p) - 1, 0, -1):
        carry = p[i] + carry * j
        q[i - 1] = carry
    return trim(q) if p[0] + carry * j == 0 else None
def pshift(p, a):
    """p(a+s) as polynomial in s"""
    r = []
    for c in reversed(p):
        r = padd(pmul(r, [a, 1]), [c] if c else [])
    return r
JS = range(0, 14)
def linfac(p):
    """p = c * prod (n-j)^e, or None"""
    e, p = {}, trim(p)
    for j in JS:
        while len(p) > 1:
            q = pdivlin(p, j)
            if q is None:
                break
            p, e[j] = q, e.get(j, 0) + 1
    return (Fr(p[0]), e) if len(p) == 1 else None
def prodlin(e):
    r = [1]
    for j, k in e.items():
        r = pmul(r, ppow(j, k))
    return r

class PMat:
    """matrix c * P(n) / prod (n-j)^den[j], P integer polynomials, c > 0 or < 0 rational"""
    def __init__(self, P, c=Fr(1), den=None):
        self.P, self.c, self.den = P, Fr(c), dict(den or {})
        self.normal()
    def normal(self):
        P = self.P
        L = 1
        for r in P:
            for p in r:
                for a in p:
                    if isinstance(a, Fr):
                        L = lcm(L, a.denominator)
        g = 0
        for r in P:
            for i, p in enumerate(r):
                r[i] = [int(a * L) for a in trim(p)]
                for a in r[i]:
                    g = gcd(g, a)
        g = g or 1
        self.P = P = [[[a // g for a in p] for p in r] for r in P]
        self.c *= Fr(g, L)
        for j in JS:
            while any(p for r in P for p in r):
                Q = [[pdivlin(p, j) for p in r] for r in P]
                if any(q is None for r in Q for q in r):
                    break
                P = Q
                self.den[j] = self.den.get(j, 0) - 1
        self.P = P
        self.den = {j: e for j, e in self.den.items() if e}
    def at(self, n):
        s = self.c
        for j, e in self.den.items():
            s *= Fr(n - j) ** (-e)
        return [[s * peval(p, n) for p in r] for r in self.P]
    def sub(self, idx):
        return PMat([[list(self.P[i][j]) for j in idx] for i in idx], self.c, self.den)
    def deg(self):
        return max(len(p) for r in self.P for p in r) - 1
    def prefactor_positive(self, n0):
        return self.c > 0 and all(j < n0 for j in self.den)

# ---------------------------------------------------------------- exact linear algebra
def ldl(M):
    """exact LDL^T over Fraction without pivoting. returns (pivots, L); stops at the first zero pivot with nonzero column"""
    n = len(M)
    A = [[Fr(x) for x in r] for r in M]
    L, d = [[Fr(0)] * n for _ in range(n)], []
    for k in range(n):
        p = A[k][k]
        d.append(p)
        L[k][k] = Fr(1)
        if p == 0:
            if any(A[i][k] for i in range(k + 1, n)):
                return d + [None], L
            continue
        for i in range(k + 1, n):
            L[i][k] = A[i][k] / p
        for i in range(k + 1, n):
            f = L[i][k]
            if f:
                for j in range(k + 1, i + 1):
                    A[i][j] -= f * A[j][k]
    return d, L
def is_pd(M):
    d, _ = ldl(M)
    return None not in d and all(x > 0 for x in d)
def is_psd(M):
    d, _ = ldl(M)          # zero pivot with zero column is fine; zero pivot with nonzero column is indefinite
    return None not in d and all(x >= 0 for x in d)
def inertia(M):
    """exact inertia by congruence with pivoting"""
    A = [[Fr(x) for x in r] for r in M]
    pos = neg = 0
    while A:
        n = len(A)
        k = next((i for i in range(n) if A[i][i] != 0), None)
        if k is None:
            ij = next(((i, j) for i in range(n) for j in range(i) if A[i][j] != 0), None)
            if ij is None:
                return pos, neg, n
            i, j = ij                                       # add row/column j to i: new diagonal 2 A_ij
            A[i] = [a + b for a, b in zip(A[i], A[j])]
            for r in A:
                r[i] += r[j]
            k = i
        p = A[k][k]
        pos, neg = pos + (p > 0), neg + (p < 0)
        rest = [i for i in range(n) if i != k]
        A = [[A[i][j] - A[i][k] * A[k][j] / p for j in rest] for i in rest]
    return pos, neg, 0
def dyadic_T(C):
    """C integer PD. Returns (T, bits): integer lower-triangular T, positive diagonal, T^t C T strictly diagonally dominant."""
    n = len(C)
    d, L = ldl([[C[n - 1 - i][n - 1 - j] for j in range(n)] for i in range(n)])
    if None in d or any(x <= 0 for x in d):
        return None
    B = 1 << 220                                            # fixed point; only a guess, the result is checked exactly
    Lf = [[(x.numerator * B) // x.denominator for x in r] for r in L]
    inv = [[0] * n for _ in range(n)]                       # inverse of the unit lower-triangular factor
    for j in range(n):
        inv[j][j] = B
        for i in range(j + 1, n):
            inv[i][j] = -sum(Lf[i][k] * inv[k][j] for k in range(j, i)) // B
    # J C J = L D L^t, so with T = J L^-t D^-1/2 J: T is lower triangular and T^t C T = I
    root = [isqrt((B * B * x.denominator) // x.numerator) for x in d]
    T0 = [[inv[n - 1 - j][n - 1 - i] * root[n - 1 - j] // B if j <= i else 0 for j in range(n)] for i in range(n)]
    r = [(C[i][i].bit_length() + 1) // 2 for i in range(n)]
    m = max(r)
    for bits in range(1, 40):
        T = []
        for i in range(n):
            q = B >> (r[i] + bits)                          # row i in units 2^-(r_i+bits)
            T.append([((2 * x + q) // (2 * q)) << (m - r[i]) for x in T0[i]])
        if all(T[i][i] > 0 for i in range(n)) and sdd_exact(C, T)[0]:
            g = 0
            for row in T:
                for x in row:
                    g = gcd(g, x)
            return [[x // g for x in row] for row in T], bits
    return None
def sdd_exact(C, T):
    n = len(C)
    if any(T[i][j] for i in range(n) for j in range(i + 1, n)) or any(T[i][i] <= 0 for i in range(n)):
        return False, None
    CT = [[sum(C[i][k] * T[k][j] for k in range(j, n)) for j in range(n)] for i in range(n)]
    B = [[sum(T[k][i] * CT[k][j] for k in range(i, n)) for j in range(n)] for i in range(n)]
    ok = all(B[i][j] == B[j][i] for i in range(n) for j in range(i)) and all(2 * B[i][i] > sum(map(abs, B[i])) for i in range(n))
    return ok, B

def expand_positive(Pm, n0, emax=12, dump=None):
    """smallest e with n^e P(n) = sum s^r C_r, all C_r PD (exact LDL^T), and exact dyadic T for each. s = n-n0."""
    P, size, tried = Pm.P, len(Pm.P), []
    if not Pm.prefactor_positive(n0):
        return {"ok": False, "why": "prefactor"}
    for e in range(emax + 1):
        S = [[pshift([0] * e + p, n0) if p else [] for p in r] for r in P]
        D = max(len(p) for r in S for p in r)
        Cs = [[[p[r] if r < len(p) else 0 for p in row] for row in S] for r in range(D)]
        bad = None
        for r in range(D - 1, -1, -1):
            if not is_pd(Cs[r]):
                bad = r
                break
        if bad is not None:
            tried.append(bad)
            continue
        info = {"ok": True, "size": size, "n_power": e, "degree": D - 1, "coef_matrices": D, "T_bits": [], "C_digits": 0, "T_digits": 0, "B_digits": 0}
        for r, C in enumerate(Cs):
            g = 0
            for row in C:
                for x in row:
                    g = gcd(g, x)
            C = [[x // g for x in row] for row in C]
            res = dyadic_T(C)
            if res is None:
                return {"ok": False, "why": "no dyadic T at power %d" % r}
            T, bits = res
            ok, B = sdd_exact(C, T)
            if not ok:
                return {"ok": False, "why": "SDD"}
            info["T_bits"].append(bits)
            for k, X in (("C_digits", C), ("T_digits", T), ("B_digits", B)):
                info[k] = max(info[k], max(len(str(abs(x))) for row in X for x in row))
            if dump is not None:
                dump.append({"C": C, "T": T})
        return info
    return {"ok": False, "why": "no multiplier up to n^%d" % emax, "first_bad": tried}

# ---------------------------------------------------------------- word patterns; the marked letter is -1
def canon(u, v):
    m, out = {}, []
    for w in (u, v):
        out.append(tuple(-1 if x == -1 else m.setdefault(x, len(m)) for x in w))
    return tuple(out)
def word_patterns(marked, L=3):
    out, todo = [], [()]
    while todo:
        w = todo.pop(0)
        out.append(w)
        if len(w) < L:
            top = max(w, default=-1)
            todo += [w + (x,) for x in (([-1] if marked else []) + list(range(top + 2)))]
    return out
def nlet(w):
    return len({x for x in w if x != -1})
def matchings(a, b):
    """partial injections [a] -> [b] as tuples with None"""
    def rec(i, used):
        if i == a:
            yield ()
            return
        for r in rec(i + 1, used):
            yield (None,) + r
        for j in range(b):
            if j not in used:
                for r in rec(i + 1, used | {j}):
                    yield (j,) + r
    return list(rec(0, frozenset()))

class Cert:
    """K(u,v) = c * k(n) / prod(n-j)^den with integer polynomials k"""
    def __init__(self, name, tamper=None):
        d = json.load(open(os.path.join(WS, CERTS[name])))
        self.name, self.m, self.side, self.n0, self.e = name, d["m"], d["side"], d["n0"], d["e"]
        self.sign = 1 if self.side == "L" else -1
        ent = d["kernel"]
        E = max(len(r["num"]) for r in ent) - 1
        raw, self.consistent = {}, True
        for idx, r in enumerate(ent):
            num = [Fr(a) for a in r["num"]]
            if tamper is not None and tamper[0] == idx:
                num[tamper[1]] += Fr(1, 1024)
            u, v = (tuple(-1 if x == "k" else x for x in r[t]) for t in "uv")
            mk = {"A0": 0, "Ak": 1}[r["X"]]
            if mk == 0 and -1 in u + v:
                self.consistent = False
            for a, b in ((u, v), (v, u)):
                key = (mk,) + canon(a, b)
                if raw.setdefault(key, num) != num:
                    self.consistent = False
        self.L = lcm(*[a.denominator for p in raw.values() for a in p])
        self.E, self.entries = E, len(ent)
        # num(1/n)/prod(1-j/n)^e_j = n^(sum e) * num(1/n) / prod (n-j)^e_j
        self.k = {key: trim([int(p[E - i] * self.L) if E - i < len(p) else 0 for i in range(E + 1)]) for key, p in raw.items()}
        self.c = Fr(1, self.L)
        self.den = {j: x for j, x in enumerate(self.e) if x}
        self.den[0] = self.den.get(0, 0) + E - sum(self.e)
        self.den = {j: x for j, x in self.den.items() if x}
    def ker(self, mk):
        return lambda u, v: self.k[(mk,) + canon(u, v)]
    def at(self, mk, n):
        s = self.c
        for j, e in self.den.items():
            s *= Fr(n - j) ** (-e)
        return {key[1:]: s * peval(p, n) for key, p in self.k.items() if key[0] == mk}

def identity_residual(C, flip=False):
    """push every kernel entry to word patterns; returns (#patterns, #nonzero)"""
    deg = 7
    acc = {}
    def put(w, p, s):
        key = canon(w, ())[0]
        acc[key] = padd(acc.get(key, []), pscale(p, s))
    for (mk, u, v), p in C.k.items():
        ru = u[::-1]
        if mk == 0:                                         # u* (I - sum A_i) v
            put(ru + v, p, 1)
            for x in range(nlet(u + v) + 1):
                put(ru + (x,) + v, p, -1)
        else:                                               # u* A_k v
            q = lambda w: tuple(99 if x == -1 else x for x in w)
            put(q(ru) + (99,) + q(v), p, 1)
    # the pushed patterns: distinct entries can give the same word, each occurrence is one factorisation of the word
    Q = pscale(prodlin({j: e for j, e in C.den.items() if e > 0}), C.L)      # K = k / (L * Q')
    neg = {j: -e for j, e in C.den.items() if e < 0}
    assert not neg
    pats = [w for w in word_patterns(False, deg)]
    bad = 0
    sg = -C.sign if flip else C.sign
    fall = pfall(0, C.m)
    for w in pats:
        lhs = acc.pop(w, [])
        if w == ():
            bad += padd(lhs, pscale(Q, -1)) != []
        elif w == tuple(range(C.m)):                       # sign * n^m/(n)_m
            bad += padd(pmul(lhs, fall), pscale(pmul(Q, [0] * C.m + [1]), -sg)) != []
        else:
            bad += lhs != []
    return len(pats), bad + len([1 for p in acc.values() if p])

# ---------------------------------------------------------------- characters and Young projectors
SHAPES = {"0": (), "1": (1,), "2": (2,), "11": (1, 1), "3": (3,), "21": (2, 1), "111": (1, 1, 1)}
# character polynomials of (N-|mu|, mu) in the basis C(a1,i) C(a2,j) C(a3,k): {(i,j,k): coefficient}
CHI = {"0": {(0, 0, 0): 1}, "1": {(1, 0, 0): 1, (0, 0, 0): -1},
       "2": {(2, 0, 0): 1, (1, 0, 0): -1, (0, 1, 0): 1}, "11": {(2, 0, 0): 1, (1, 0, 0): -1, (0, 0, 0): 1, (0, 1, 0): -1},
       "3": {(3, 0, 0): 1, (2, 0, 0): -1, (1, 1, 0): 1, (0, 1, 0): -1, (0, 0, 1): 1},
       "21": {(3, 0, 0): 2, (2, 0, 0): -2, (1, 0, 0): 1, (0, 0, 1): -1},
       "111": {(3, 0, 0): 1, (2, 0, 0): -1, (1, 0, 0): 1, (0, 0, 0): -1, (1, 1, 0): -1, (0, 1, 0): 1, (0, 0, 1): 1}}
def chi_eval(sh, a1, a2, a3):
    return sum(c * comb(a1, i) * comb(a2, j) * comb(a3, k) for (i, j, k), c in CHI[sh].items())
def mn(la, rho, memo={}):
    """Murnaghan-Nakayama through beta numbers"""
    if not rho:
        return 1
    key = (la, rho)
    if key not in memo:
        r, L = rho[0], len(la)
        beta = [la[i] + L - 1 - i for i in range(L)]
        tot = 0
        for i, b in enumerate(beta):
            if b - r >= 0 and b - r not in beta:
                sg = (-1) ** sum(b - r < x < b for x in beta)
                nb = sorted(beta[:i] + beta[i + 1:] + [b - r], reverse=True)
                tot += sg * mn(tuple(nb[t] - (L - 1 - t) for t in range(L)), rho[1:])
        memo[key] = tot
    return memo[key]
def partitions(n, m=None):
    m = m or n
    if n == 0:
        yield ()
    for k in range(min(n, m), 0, -1):
        for r in partitions(n - k, k):
            yield (k,) + r
def cyc3(g):
    a, seen = [0, 0, 0, 0], set()
    for i in range(len(g)):
        if i not in seen:
            l, x = 0, i
            while x not in seen:
                seen.add(x)
                x = g[x]
                l += 1
            if l <= 3:
                a[l] += 1
    return a[1:]

def coset_avg(sh, c, t, h):
    """(N-c)_3 * 6 * average of chi over {g : g(x_i) = y_i}, polynomial in n (N = n-h). t: x_i = y_t(i)."""
    f = 2 * c - sum(j is not None for j in t)
    lab_y = {}
    for i, j in enumerate(t):
        if j is not None:
            lab_y[j] = i
    nxt = c
    for j in range(c):
        if j not in lab_y:
            lab_y[j] = nxt
            nxt += 1
    g = {i: lab_y[i] for i in range(c)}
    ginv = {b: a for a, b in g.items()}
    tot = []
    for (i1, i2, i3), co in CHI[sh].items():
        s = i1 + 2 * i2 + 3 * i3
        for r in range(s + 1):                              # r points outside the f labelled ones
            if s - r > f:
                continue
            for A in combinations(range(f), s - r):
                pts = list(A) + [100 + x for x in range(r)]
                for im in permutations(pts):
                    q = dict(zip(pts, im))
                    a = cyc3([pts.index(q[x]) for x in pts])
                    if a != [i1, i2, i3]:
                        continue
                    if any((x in g and g[x] != y) or (y in ginv and ginv[y] != x) for x, y in q.items()):
                        continue
                    e = sum(x not in g for x in pts)
                    # C(N-f, r) / (N-c)_e, times 6 (N-c)_3
                    term = pscale(pmul(pfall(h + f, r), pfall(h + c + e, 3 - e)), co * (6 // factorial(r)))
                    tot = padd(tot, term)
    return tot

def group_elements(sh):
    """elements c_a of the group algebra of S_c acting on positions, x -> x o sigma"""
    mu = SHAPES[sh]
    c = sum(mu)
    I = list(permutations(range(c)))
    sgn = lambda s: (-1) ** sum(s[i] > s[j] for i in range(c) for j in range(i + 1, c))
    if sh in ("0", "1"):
        return [{I[0]: 1}]
    if sh in ("2", "3"):
        return [{s: 1 for s in I}]
    if sh in ("11", "111"):
        return [{s: sgn(s) for s in I}]
    # (2,1): 6 * (1 - R_12)/2 * e_21, and R_23 times it.  R_s R_t : x -> x o t o s
    mulR = lambda s, t: tuple(t[s[i]] for i in range(3))
    def times(a, b):
        r = {}
        for s, x in a.items():
            for t, y in b.items():
                r[mulR(s, t)] = r.get(mulR(s, t), 0) + x * y
        return {k: v for k, v in r.items() if v}
    e, cy, cy2, s12, s23 = (0, 1, 2), (1, 2, 0), (2, 0, 1), (1, 0, 2), (0, 2, 1)
    P = times({e: 1, s12: -1}, {e: 2, cy: -1, cy2: -1})
    return [P, times({s23: 1}, P)]

def features(sh, marked):
    c = sum(SHAPES[sh])
    return [(p, S, a) for p in word_patterns(marked) for S in combinations(range(nlet(p)), c) for a in range(2 if sh == "21" else 1)]

class Setup:
    """per shape and h: weight polynomials for the projector trace, frame sums F0"""
    def __init__(self, sh, h):
        self.sh, self.h, self.c = sh, h, sum(SHAPES[sh])
        c = self.c
        self.G = group_elements(sh)
        types = matchings(c, c)
        base = {t: pmul(pfall(h + c, c - sum(j is not None for j in t)), coset_avg(sh, c, t, h)) for t in types}
        f0 = {t: self.frame_sum(t) for t in types}
        self.W, self.F = {}, {}
        for t in types:
            for a, ca in enumerate(self.G):
                for b, cb in enumerate(self.G):
                    w, f = [], []
                    for s, x in ca.items():
                        for r, y in cb.items():
                            tt = [None] * c
                            for i, j in enumerate(t):
                                if j is not None:
                                    tt[s[i]] = r[j]
                            w = padd(w, pscale(base[tuple(tt)], x * y))
                            f = padd(f, pscale(f0[tuple(tt)], x * y))
                    self.W[t, a, b], self.F[t, a, b] = w, f
        self.wden = {}
        for i in range(3):
            self.wden[h + c + i] = self.wden.get(h + c + i, 0) + 1
    def frame_sum(self, t):
        """sum over p in [N]_{2c} of D(p)(u) D(p)(v) when u_S = X, v_T = Y, X_i = Y_t(i)"""
        c, tot = self.c, []
        lab = [("m", t[i]) if t[i] is not None else ("x", i) for i in range(c)]
        labY = [("m", j) if j in t else ("y", j) for j in range(c)]
        for e1 in product((0, 1), repeat=c):
            for e2 in product((0, 1), repeat=c):
                pin, ok = {}, True
                for i in range(c):
                    for slot, val in (((i, e1[i]), lab[i]), ((i, e2[i]), labY[i])):
                        ok &= pin.setdefault(slot, val) == val
                if ok and len(set(pin.values())) == len(pin):
                    f = len(pin)
                    tot = padd(tot, pscale(pfall(self.h + f, 2 * c - f), (-1) ** (sum(e1) + sum(e2))))
        return tot

def block(st, ker, feats, c=Fr(1), den=None, only=None):
    """M_ab(n) = tr(e_lambda Phi_a^t K Phi_b)/dim lambda as a PMat"""
    m = len(feats)
    P = [[None] * m for _ in range(m)]
    cache = {}
    for i, (p, S, a) in enumerate(feats):
        for j, (q, T, b) in enumerate(feats):
            if j > i:
                continue
            if only is not None and (i, j) != only:
                P[i][j] = P[j][i] = []
                continue
            bp, bq, cc, tot = nlet(p), nlet(q), st.c, []
            for mu in matchings(bp, bq):
                t = tuple(T.index(mu[s]) if mu[s] in T else None for s in S)
                w = st.W[t, a, b]
                if not w:
                    continue
                key = (p, q, mu)
                if key not in cache:
                    vv = tuple(-1 if x == -1 else (mu.index(x) if x in mu else 50 + x) for x in q)
                    cache[key] = ker(p, vv)
                k = cache[key]
                if not k:
                    continue
                fixed = 2 * cc - sum(x is not None for x in t)
                total = bp + bq - sum(x is not None for x in mu)
                tot = padd(tot, pmul(pmul(k, pfall(st.h + fixed, total - fixed)), w))
            P[i][j] = tot
            P[j][i] = list(tot)
    d = dict(den or {})
    for j, e in st.wden.items():
        d[j] = d.get(j, 0) + e
    return PMat(P, c / 6, d)
def delta(u, v):
    return [1] if u == v else []

def averaged(M, st, fe):
    """D M D with D = diag 1/(N-c)_{b-c}: each feature becomes an average over its free letters (positive diagonal congruence).
    returns the PMat and the polynomials (N-c)_{b-c}"""
    f = [pfall(st.h + st.c, nlet(p) - st.c) for p, _, _ in fe]
    top = pfall(st.h + st.c, 3 - st.c)
    g = [pfall(st.h + nlet(p), 3 - nlet(p)) for p, _, _ in fe]           # top / f
    d = dict(M.den)
    for j, e in linfac(top)[1].items():
        d[j] = d.get(j, 0) + 2 * e
    return PMat([[pmul(pmul(M.P[i][j], g[i]), g[j]) for j in range(len(fe))] for i in range(len(fe))], M.c, d), f

def small_inverse(G):
    """inverse of a PMat of size <= 3 by cofactors; returns PMat"""
    n, P = len(G.P), G.P
    if n == 1:
        adj, det = [[[1]]], P[0][0]
    elif n == 2:
        adj = [[P[1][1], pscale(P[0][1], -1)], [pscale(P[1][0], -1), P[0][0]]]
        det = padd(pmul(P[0][0], P[1][1]), pscale(pmul(P[0][1], P[1][0]), -1))
    else:
        def cof(i, j):
            r = [x for x in range(3) if x != i]
            s = [x for x in range(3) if x != j]
            q = padd(pmul(P[r[0]][s[0]], P[r[1]][s[1]]), pscale(pmul(P[r[0]][s[1]], P[r[1]][s[0]]), -1))
            return pscale(q, (-1) ** (i + j))
        adj = [[cof(j, i) for j in range(3)] for i in range(3)]
        det = []
        for j in range(3):
            det = padd(det, pmul(P[0][j], cof(0, j)))
    fc = linfac(det)
    if fc is None:
        raise ValueError("determinant does not split")
    d = {j: -e for j, e in G.den.items()}
    for j, e in fc[1].items():
        d[j] = d.get(j, 0) + e
    return PMat([[list(x) for x in r] for r in adj], 1 / (G.c * fc[0]), d)
def pm_mul(A, B):
    n, m, k = len(A.P), len(B.P[0]), len(B.P)
    P = [[[] for _ in range(m)] for _ in range(n)]
    for i in range(n):
        for j in range(m):
            t = []
            for l in range(k):
                if A.P[i][l] and B.P[l][j]:
                    t = padd(t, pmul(A.P[i][l], B.P[l][j]))
            P[i][j] = t
    d = dict(A.den)
    for j, e in B.den.items():
        d[j] = d.get(j, 0) + e
    return PMat(P, A.c * B.c, d)
def direct_sum(blocks, groups, n):
    """common denominator form of a block diagonal PMat"""
    den = {}
    for b in blocks:
        for j, e in b.den.items():
            den[j] = max(den.get(j, 0), e)
    P = [[[] for _ in range(n)] for _ in range(n)]
    for b, g in zip(blocks, groups):
        f = prodlin({j: den[j] - b.den.get(j, 0) for j in den if den[j] - b.den.get(j, 0)})
        for x, i in enumerate(g):
            for y, j in enumerate(g):
                P[i][j] = pscale(pmul(b.P[x][y], f), b.c)
    return PMat(P, 1, den)

def dimpoly(sh, h):
    """dimension of (N-|mu|, mu): value of the character polynomial at the identity, a1 = N"""
    r = []
    for (i, j, k), c in CHI[sh].items():
        if j == k == 0:
            r = padd(r, pscale(pfall(h, i), Fr(c, factorial(i))))
    return r

# ---------------------------------------------------------------- tasks
def task_characters(N):
    out = []
    bad = 0
    classes = list(partitions(N))
    for sh, mu in SHAPES.items():
        la = (N - sum(mu),) + mu
        nrm = Fr(0)
        for rho in classes:
            x = mn(la, rho)
            bad += x != chi_eval(sh, rho.count(1), rho.count(2), rho.count(3))
            z = 1
            for r in set(rho):
                z *= r ** rho.count(r) * factorial(rho.count(r))
            nrm += Fr(x * x, z)
        bad += nrm != 1
    out.append(("C1.2 characters of S_%d: polynomials = Murnaghan-Nakayama on all %d classes, norm 1, 7 shapes" % (N, len(classes)), bad == 0, ""))
    bad = cnt = 0
    for sh in SHAPES:
        c = sum(SHAPES[sh])
        if c == 0 or (N == 10 and c == 1):
            continue
        for t in matchings(c, c):
            y, nxt = [None] * c, c
            for i, j in enumerate(t):
                if j is not None:
                    y[j] = i
            for j in range(c):
                if y[j] is None:
                    y[j] = nxt
                    nxt += 1
            rest = [x for x in range(N) if x not in y]
            tot = num = 0
            if sh in ("1", "2", "3"):
                hist = {}
                for im in permutations(rest):
                    a = tuple(cyc3(y + list(im)))
                    hist[a] = hist.get(a, 0) + 1
                task_characters.h[N, c, t] = hist
            for a, k in task_characters.h[N, c, t].items():
                tot += k * chi_eval(sh, *a)
                num += k
            cnt += 1
            bad += Fr(peval(coset_avg(sh, c, t, 0), N), 6 * (N - c) * (N - c - 1) * (N - c - 2)) != Fr(tot, num)
    out.append(("C1.2 coset averages of the characters = enumeration in S_%d" % N, bad == 0, "%d cosets" % cnt))
    # projector matrices on injections [N]_c
    worst = 0.0
    for c in (1, 2, 3):
        X = list(permutations(range(N), c))
        A = np.array(X)
        code = np.zeros((len(X), len(X)), dtype=int)
        for i in range(c):
            for j in range(c):
                code += (A[:, None, i] == A[None, :, j]) * (j + 1) * 4 ** i
        Ps = {}
        for sh, mu in SHAPES.items():
            if sum(mu) != c:
                continue
            lut = np.zeros(4 ** c)
            dim = float(peval(dimpoly(sh, 0), N))
            for t in matchings(c, c):
                k = sum((j + 1) * 4 ** i for i, j in enumerate(t) if j is not None)
                lut[k] = float(Fr(peval(coset_avg(sh, c, t, 0), N), 6 * (N - c) * (N - c - 1) * (N - c - 2))) * dim / len(X)
            Ps[sh] = lut[code]
            worst = max(worst, abs(np.trace(Ps[sh]) - dim * (2 if sh == "21" else 1)))
        for a in Ps:
            for b in Ps:
                worst = max(worst, np.abs(Ps[a] @ Ps[b] - (Ps[a] if a == b else 0)).max())
    out.append(("C1.2 projector matrices on injections of S_%d: idempotent, orthogonal, trace = dim * multiplicity" % N, worst < 1e-10, "max error %.1e" % worst))
    return out, {}
task_characters.h = {}

def task_identity(name):
    out = []
    C = Cert(name)
    nk = [sum(1 for k in C.k if k[0] == m) for m in (0, 1)]
    out.append(("C1.1 %s format: %d entries, symmetric, %d + %d ordered orbits, denominator prod_(j<m)(1-jx)" % (name, C.entries, nk[0], nk[1]),
                C.consistent and nk == [381, 1519] and C.e == [0] + [1] * (C.m - 1), ""))
    p, bad = identity_residual(C)
    out.append(("C1.1 %s identity 1 %s W on every word pattern of length <= 7, exact in n" % (name, "+" if C.sign > 0 else "-"), (p, bad) == (1156, 0), "%d patterns, %d nonzero" % (p, bad)))
    r = [identity_residual(C, flip=True)[1]] + [identity_residual(Cert(name, tamper=t))[1] for t in ((0, 0), (500, 2), (1007, 1))]
    out.append(("C1.4 %s controls: wrong sign and three tampered entries are rejected" % name, all(r), str(r)))
    return out, {}

def label(sh, mk):
    return ("Ak_" if mk else "A0_") + sh

def build(name, sh, mk):
    C = Cert(name)
    st, fe = Setup(sh, mk), features(sh, mk)
    return C, st, fe, block(st, C.ker(mk), fe, C.c, C.den)

def lean_dump(name, lab, what, data):
    d = os.path.join(WS, "logs", "m7_r2_sdd")
    os.makedirs(d, exist_ok=True)
    json.dump(data, open(os.path.join(d, "%s_%s_%s.json" % (name, lab, what)), "w"))

def positivity(name, lab, what, PM, n0, special, y=None):
    """returns (ok, info). special: the block with the forced kernel (trivial isotype of K_1, side U)"""
    dump = []
    if not special:
        info = expand_positive(PM, n0, dump=dump)
        lean_dump(name, lab, what, dump)
        return info["ok"], info
    m = len(PM.P)
    ker_ok = all(trim(sum_polys([pmul(PM.P[i][j], y[j]) for j in range(m)])) == [] for i in range(m)) and y[0] != []
    Q = PM.sub(range(1, m))
    tail = 32 if name == "U7" else 29
    pts = all(Q.prefactor_positive(n) and is_pd(Q.at(n)) for n in range(n0, tail))
    ptT = []
    for n in range(n0, tail):
        V = [[peval(p, n) for p in r] for r in Q.P]
        g = 0
        for r in V:
            for x in r:
                g = gcd(g, x)
        res = dyadic_T([[x // g for x in r] for r in V])
        ptT.append(res is not None and res[1])
    info = expand_positive(Q, tail, dump=dump)
    lean_dump(name, lab, what, dump)
    info.update(kernel_vector_exact=ker_ok, exact_points="n = %d..%d" % (n0, tail - 1), points_ok=pts, point_T_bits=ptT, tail_from=tail)
    return ker_ok and pts and all(ptT) and info["ok"], info
def sum_polys(ps):
    t = []
    for p in ps:
        t = padd(t, p)
    return t

def task_block(arg):
    name, sh, mk = arg
    lab, out, info = label(sh, mk), [], {}
    C, st, fe, M = build(name, sh, mk)
    n0, m = C.n0, len(fe)
    special = C.side == "U" and lab == "Ak_0"
    # exponent-weighted kernel vector y_w = n^-|w|, scaled by n^3
    y = [[0] * (3 - len(p)) + [1] for p, _, _ in fe]
    Mav, fpol = averaged(M, st, fe)
    ok, inf = positivity(name, lab, "M", Mav, n0, special, [pmul(a, b) for a, b in zip(y, fpol)])
    info["M"] = inf
    head = "C1.3" if C.m == 7 else "C3 (m = 6)"
    if C.m == 7:
        out.append(("%s %s:%s (size %d) positive for all n >= %d: exact LDL^T and exact dyadic SDD of every coefficient matrix" % (head, name, lab, m, n0), ok,
                    "n^%s, degree %s, T bits <= %s" % (inf.get("n_power"), inf.get("degree"), max(inf.get("T_bits") or [-1])) if inf["ok"] else str(inf)))
        if special:
            out.append(("C1.4 U7:Ak_0 vector n^-|w| is in the kernel identically in n", inf["kernel_vector_exact"], ""))
    below = [] if name == "U6" else [n0 - 1]                # at n = 6 the letters other than k are too few for the shapes with c = 3
    if below:
        info["pd_below_n0"] = is_psd(M.at(n0 - 1))
    # ---- Gram matrix of the features and frame matrix
    G = block(st, delta, fe)
    groups, seen = [], {}
    for i, (p, _, _) in enumerate(fe):
        seen.setdefault(p, []).append(i)
    groups = list(seen.values())
    offdiag = any(G.P[i][j] for i in range(m) for j in range(m) if fe[i][0] != fe[j][0])
    Gi = direct_sum([small_inverse(G.sub(g)) for g in groups], groups, m)
    gi = all(expand_positive(G.sub(g), 2 * 3 + mk)["ok"] for g in groups)
    out.append(("C1.2 %s:%s Gram matrix of the features positive definite for all n >= %d (basis independent)" % (name, lab, 6 + mk), gi and not offdiag, ""))
    # constant e_lambda: Sum_p Psi_a Psi_a^t = e * w_a w_a^t, so M[F_aa]_aa = e * G_aa^2
    p0, S0, a0 = fe[-1]
    i0 = m - 1
    def kF(u, v):
        if canon(v, ())[0] != p0:
            return []
        # letters of u are 0..b-1 and v uses the same names where matched
        nm = {}
        for x, z in zip(v, p0):
            if x != -1:
                nm[z] = x
        t = tuple(next((jj for jj, tj in enumerate(S0) if nm[tj] == s), None) for s in S0)
        return st.F[t, a0, a0]
    MF = block(st, kF, fe, only=(i0, i0))
    e1, e2 = linfac(MF.P[i0][i0]), linfac(G.P[i0][i0])
    ec, ed = MF.c * e1[0] / (G.c * e2[0]) ** 2, {}
    for d, s in ((e1[1], 1), (MF.den, -1), (e2[1], -2), (G.den, 2)):
        for j, x in d.items():
            ed[j] = ed.get(j, 0) + s * x
    ed = {j: x for j, x in ed.items() if x}
    N = pm_mul(pm_mul(Gi, M), Gi)
    N = PMat(N.P, N.c / ec, {j: N.den.get(j, 0) + ed.get(j, 0) for j in set(N.den) | set(ed)})
    out.append(("C3.1 %s:%s constant e_lambda positive for n >= %d" % (name, lab, n0), ec > 0 and all(j < n0 for j in ed), ""))
    info["e_lambda"] = {"c": str(ec), "powers_of_(n-j)": ed}
    if special:                                             # kernel vector of N is G y
        yN = [sum_polys([pmul(G.P[i][j], y[j]) for j in range(m)]) for i in range(m)]
    else:
        yN = None
    okN, infN = positivity(name, lab, "N", N, n0, special, yN)
    info["N"] = infN
    out.append(("C3.2 %s:%s frame matrix N(n): every coefficient matrix positive definite, exact LDL^T and dyadic SDD" % (name, lab), okN,
                "n^%s, degree %s, T bits <= %s, digits C/T/B %s/%s/%s" % (infN.get("n_power"), infN.get("degree"), max(infN.get("T_bits") or [-1]), infN.get("C_digits"), infN.get("T_digits"), infN.get("B_digits")) if infN["ok"] else str(infN)))
    if name == "U7" and special:                            # shorter treatment than n = 9..31 plus a tail from 32
        Q = N.sub(range(1, m))
        dump = []
        i10, i9 = expand_positive(Q, 10, dump=dump), expand_positive(Q, 9, emax=12)
        lean_dump(name, lab, "Ntail10", dump)
        out.append(("C3.2 U7:Ak_0 frame matrix: n = 9 alone and one expansion in s = n - 10 suffice", is_pd(Q.at(9)) and i10["ok"], "n^%s, degree %s" % (i10.get("n_power"), i10.get("degree"))))
        out.append(("C3.2 U7:Ak_0 frame matrix: a single expansion in s = n - 9 also works", i9["ok"], "n^%s, degree %s" % (i9.get("n_power"), i9.get("degree"))))
        info["N_tail10"], info["N_tail9"] = i10, i9
    ine = {}
    for n in below + [n0, n0 + 1, 50]:
        ine[n] = (inertia(M.at(n)), inertia(N.at(n)))
    want = (m - special, 0, int(special))
    out.append(("C3.1 %s:%s inertia of N = inertia of M at n in %s; equal to %s for n >= %d" % (name, lab, list(ine), want, n0),
                all(a == b for a, b in ine.values()) and all(ine[n][0] == want for n in ine if n >= n0), "at n = %d: %s" % (n0 - 1, ine[n0 - 1][0]) if below else ""))
    info["inertia"] = {str(n): [list(a), list(b)] for n, (a, b) in ine.items()}
    return out, {"kind": "block", "cert": name, "lab": lab, "info": info, "N": (N.P, N.c, N.den),
                 "Mat": M.at(n0), "Gat": G.at(n0), "dim": int(peval(dimpoly(sh, mk), n0))}

def task_star(arg):
    """equation (*) on all ordered orbits: K(u,v) = sum_lambda sum_ab N_ab F_ab(u,v), exact in n"""
    name, mk, Ns = arg
    C = Cert(name)
    den = dict(C.den)
    for sh, (P, c, d) in Ns.items():
        for j, e in d.items():
            den[j] = max(den.get(j, 0), e)
    cst = lcm(C.c.denominator, *[c.denominator for _, c, _ in Ns.values()])
    cof = lambda c, d: pscale(prodlin({j: den[j] - d.get(j, 0) for j in den if den[j] - d.get(j, 0)}), int(c * cst))
    left = cof(C.c, C.den)
    pre = {}
    for sh, (P, c, d) in Ns.items():
        fe = features(sh, mk)
        by = {}
        for i, (p, S, a) in enumerate(fe):
            by.setdefault(p, []).append((i, S, a))
        pre[sh] = (P, cof(c, d), Setup(sh, mk), by)
    cnt = bad = 0
    for p in word_patterns(mk):
        for q in word_patterns(mk):
            for mu in matchings(nlet(p), nlet(q)):
                vv = tuple(-1 if x == -1 else (mu.index(x) if x in mu else 50 + x) for x in q)
                tot = pscale(pmul(C.ker(mk)(p, vv), left), -1)
                for sh, (P, cf, st, by) in pre.items():
                    part = []
                    for i, S, a in by.get(p, []):
                        for j, T, b in by.get(q, []):
                            t = tuple(T.index(mu[s]) if mu[s] in T else None for s in S)
                            f = st.F[t, a, b]
                            if f and P[i][j]:
                                part = padd(part, pmul(P[i][j], f))
                    tot = padd(tot, pmul(part, cf))
                cnt += 1
                bad += tot != []
    exp = 1519 if mk else 381
    D = {str(j): e for j, e in sorted(den.items())}
    return [("C3.1 %s:K_%d equation (*) on all ordered orbits, exact in n; denominator positive for n >= %d" % (name, mk, C.n0),
             cnt == exp and bad == 0 and all(j < C.n0 for j in den), "%d orbits, %d nonzero, D = %s" % (cnt, bad, D))], {"kind": "star", "cert": name, "K": mk, "D": D}

# ---------------------------------------------------------------- full kernels and random matrices
def all_words(n, L=3):
    A = [np.zeros((1, 0), dtype=int)]
    for l in range(1, L + 1):
        A.append(np.array(list(product(range(n), repeat=l))))
    return A
def full_kernel(C, mk, n):
    """dense matrix over all words, marked letter 0"""
    vals = C.at(mk, n)
    W = all_words(n)
    sizes = [len(a) for a in W]
    off = np.cumsum([0] + sizes)
    K = np.zeros((off[-1], off[-1]))
    rel = {}
    for a in range(4):
        for b in range(4):
            U, V = W[a], W[b]
            seq = [U[:, None, i] for i in range(a)] + [V[None, :, j] for j in range(b)]
            code = np.zeros((sizes[a], sizes[b]), dtype=int)
            for i, x in enumerate(seq):                     # first index with the same letter; 7 = marked
                lab = np.full(np.broadcast(code, x).shape, i)
                for j in range(i - 1, -1, -1):
                    lab = np.where(seq[j] == x, j, lab)
                if mk:
                    lab = np.where(x == 0, 7, lab)
                code = code * 8 + lab
            uq, inv = np.unique(code, return_inverse=True)
            v = []
            for z in uq:
                dig = []
                for _ in range(a + b):
                    dig.append(int(z % 8))
                    z //= 8
                dig = [-1 if x == 7 else x for x in dig[::-1]]
                v.append(float(vals[canon(tuple(dig[:a]), tuple(dig[a:]))]))
            K[off[a]:off[a + 1], off[b]:off[b + 1]] = np.array(v)[inv].reshape(code.shape)
    return K

def task_full(arg):
    name, mk, blocks = arg
    C = Cert(name)
    n = C.n0
    K = full_kernel(C, mk, n)
    ev = np.linalg.eigvalsh(K)
    got = []
    for M, G, dim in blocks:
        g = np.array([[float(x) for x in r] for r in G])
        a = np.array([[float(x) for x in r] for r in M])
        Li = np.linalg.inv(np.linalg.cholesky(g))
        got += list(np.repeat(np.linalg.eigvalsh(Li @ a @ Li.T), dim))
    got = np.sort(got)
    ok = len(got) == len(ev)
    err = float(np.abs(got - ev).max() / ev[-1]) if ok else 9.0
    nul = int((np.abs(ev) < 1e-9 * ev[-1]).sum())
    want = int(C.side == "U" and mk == 1)
    return [("C1.4 %s:K_%d at n = %d: spectrum of the full %d x %d kernel = spectra of the blocks with multiplicity dim(lambda)" % (name, mk, n, len(ev), len(ev)),
             ok and err < 1e-10 and nul == want and ev[want] > 0, "relative error %.1e, nullity %d, smallest nonzero eigenvalue %.3e" % (err, nul, ev[want]))], {}

def W_float(A, m):
    n, d = len(A), A[0].shape[0]
    f = {0: np.eye(d, dtype=complex)}
    for _ in range(m):
        g = {}
        for S, X in f.items():
            for i in range(n):
                if not S >> i & 1:
                    T = S | 1 << i
                    Y = X @ A[i]
                    g[T] = g[T] + Y if T in g else Y
        f = g
    c = 1.0
    for i in range(m):
        c *= n / (n - i)
    return c * sum(f.values())

def task_random(arg):
    name, n = arg
    C = Cert(name)
    K0, K1 = full_kernel(C, 0, n), full_kernel(C, 1, n)
    rng = np.random.default_rng(20261221 + 100 * n + C.sign)
    worst, low = 0.0, 1.0
    for d in (2, 3):
        for slack in (0.0, 0.3):
            A = []
            for i in range(n):
                r = 1 + (i % d)
                X = rng.normal(size=(d, r)) + 1j * rng.normal(size=(d, r))
                A.append(X @ X.conj().T * rng.uniform(0.2, 1.5))
            S = sum(A)
            w, V = np.linalg.eigh(S)
            R = V @ np.diag(w ** -0.5) @ V.conj().T
            A = [R @ X @ R for X in A]                      # sum = I
            if slack:
                Q = np.diag(np.linspace(1, 1 - slack, d)) ** 0.5
                A = [Q @ X @ Q for X in A]
            A0 = np.eye(d) - sum(A)
            def words(B):
                lv = [np.eye(d, dtype=complex)[None]]
                B = np.array(B)
                for _ in range(3):
                    lv.append(np.einsum("aij,bjk->abik", lv[-1], B).reshape(-1, d, d))
                return np.concatenate(lv)
            def sandwich(K, X, wd):
                T = (K @ wd.reshape(len(wd), -1)).reshape(-1, d, d)
                return np.einsum("aji,jk,akl->il", wd.conj(), X, T)
            tot = sandwich(K0, A0, words(A))
            low = min(low, np.linalg.eigvalsh((tot + tot.conj().T) / 2)[0])
            for k in range(n):
                B = list(A)
                B[0], B[k] = B[k], B[0]
                Z = sandwich(K1, A[k], words(B))
                low = min(low, np.linalg.eigvalsh((Z + Z.conj().T) / 2)[0])
                tot = tot + Z
            err = np.abs(tot - (np.eye(d) + C.sign * W_float(A, C.m))).max()
            worst = max(worst, err)
    return [("C1.4 %s random complex PSD tuples n = %d, d = 2, 3, sum = I and sum < I" % (name, n), worst < 1e-12 and low > -1e-12,
             "max error %.2e, smallest eigenvalue of a summand %.1e" % (worst, low))], {}

# ---------------------------------------------------------------- Check 2: exact witnesses
def omat(M):
    a = np.empty((len(M), len(M[0])), dtype=object)
    for i, r in enumerate(M):
        for j, x in enumerate(r):
            a[i, j] = x
    return a
def W_exact(A, m):
    """sum over all injective m-tuples of the ordered products, by the number of letters used (integer matrices)"""
    n = len(A)
    f = {0: None}
    for _ in range(m):
        g = {}
        for S, X in f.items():
            for i in range(n):
                if not S >> i & 1:
                    T = S | 1 << i
                    Y = A[i] if X is None else X.dot(A[i])
                    g[T] = g[T] + Y if T in g else Y
        f = g
    r = None
    for X in f.values():
        r = X if r is None else r + X
    return r
def int_form(A):
    q = lcm(*[Fr(x).denominator for X in A for r in X for x in r])
    return q, [omat([[int(Fr(x) * q) for x in r] for r in X]) for X in A]
def family(n, beta, kap):
    """I - beta P + beta n z z^t + kappa (1 z^t + z 1^t), z = e_j - 1/n"""
    out = []
    for j in range(n):
        z = [Fr(i == j) - Fr(1, n) for i in range(n)]
        out.append([[Fr(a == b) - beta * (Fr(a == b) - Fr(1, n)) + beta * n * z[a] * z[b] + kap * (z[a] + z[b]) for b in range(n)] for a in range(n)])
    return out
def check_unital(A, n):
    d = len(A[0])
    return all(is_psd(X) and all(X[i][j] == X[j][i] for i in range(d) for j in range(d)) for X in A) and \
        all(sum(X[i][j] for X in A) == (n if i == j else 0) for i in range(d) for j in range(d))
def eig_ones(W):
    """value c with W 1 = c 1, or None"""
    s = [sum(r) for r in W]
    return s[0] if all(x == s[0] for x in s) else None

def task_witness(which):
    out, m = [], 7
    fall = lambda n: factorial(n) // factorial(n - 7)
    if which == "desa":
        # kappa^2 = 1/(n-1), beta = 0: entries in Q(sqrt(n-1)).  Exact arithmetic in Q(sqrt r) as pairs, embedded in 2x2 blocks
        for n, val in ((7, Fr(-337, 216)), (8, Fr(-64, 49)), (9, Fr(-559, 512))):
            r = n - 1
            # x + y sqrt(r) -> [[x, r y],[y, x]] is a ring homomorphism, exact over Q
            A, ok = [], True
            for j in range(n):
                z = [Fr(i == j) - Fr(1, n) for i in range(n)]
                X = [[Fr(0)] * (2 * n) for _ in range(2 * n)]
                for a in range(n):
                    for b in range(n):
                        x, y = Fr(a == b), Fr(z[a] + z[b], 1) / r        # kappa = sqrt(r)/r
                        X[2 * a][2 * b], X[2 * a][2 * b + 1], X[2 * a + 1][2 * b], X[2 * a + 1][2 * b + 1] = x, r * y, y, x
                A.append(X)
            # A_j = I + kappa (1 z^t + z 1^t): on span(1,z) eigenvalues 1 +- kappa sqrt(n) |z| ; kappa^2 n |z|^2 = kappa^2 (n-1) = 1, so PSD with eigenvalues 0, 1, 2
            q, B = int_form(A)
            for X in B:
                Y = X.dot(X).dot(X) - 3 * q * X.dot(X) + 2 * q * q * X         # A(A-1)(A-2) = 0 and A symmetric over Q(sqrt r) => spectrum in {0,1,2}
                ok &= not Y.any()
            S = sum(B)
            ok &= all(S[i, j] == (n * q if i == j else 0) for i in range(2 * n) for j in range(2 * n))
            W = W_exact(B, 7)
            v = [1, 0] * n                                                    # the vector 1 of R^n
            w = W.dot(omat([[x] for x in v]))
            got = [Fr(int(x[0]), q ** 7 * fall(n)) for x in w]
            ok &= got == [val * x for x in v]
            out.append(("C2.1 (7,%d) De Sa, exact in Q(sqrt %d): A(A-1)(A-2) = 0, sum = nI, W 1 = c 1" % (n, r), ok and val < -1, str(val)))
    if which == "rational":
        lst = [(7, Fr(0), Fr(2, 5)), (7, Fr(1, 10), Fr(1, 2)), (8, Fr(0), Fr(4, 11)), (8, Fr(0), Fr(3, 8)), (8, Fr(1, 8), Fr(1, 2)), (9, Fr(1, 25), Fr(2, 5)), (9, Fr(1, 20), Fr(2, 5)), (9, Fr(1, 18), Fr(5, 12))]
        for n, be, ka in lst:
            A = family(n, be, ka)
            q, B = int_form(A)
            W = W_exact(B, 7)
            c = eig_ones(W)
            v = Fr(int(c), q ** 7 * fall(n)) if c is not None else None
            out.append(("C2.1 (7,%d) pure rational, beta = %s, kappa = %s, integer scale %d: PSD, sum = nI, W 1 = c 1 with c < -1" % (n, be, ka, q), check_unital(A, n) and v is not None and v < -1, "%s = %.6f" % (v, float(v))))
    if which == "n10":
        d = json.load(open(os.path.join(WS, "m7_witness_n10_rational.json")))
        A = [omat(X) for X in d["integer_matrices"]]
        q, n = d["denominator"], 10
        S = sum(A)
        psd = all((X == X.T).all() and is_psd(X.tolist()) for X in A) and len(A) == n
        lam = Fr(145, 144)
        gap = [[lam * n * q * (i == j) - S[i, j] for j in range(10)] for i in range(10)]
        lam_exact = is_psd(gap) and inertia(gap)[2] >= 1
        W = W_exact(A, 7)
        c = eig_ones(W)
        ratio = -Fr(int(c), q ** 7 * fall(n)) / lam ** 7
        out.append(("C2.2 (7,10) file: PSD, lambda_max(sum/10) = 145/144 exactly (gap PSD and singular), -c/lambda^7", psd and lam_exact and ratio == Fr(d["ratio"]) == Fr(1383778589539536, 1347646586640625) and ratio > 1, "%s = %.6f" % (ratio, float(ratio))))
        for be, ka, val in ((Fr(11, 200), Fr(2, 5), Fr(-65667056049, 62500000000)), (Fr(2, 35), Fr(2, 5), None), (Fr(1, 18), Fr(2, 5), None)):
            A = family(n, be, ka)
            q, B = int_form(A)
            c = eig_ones(W_exact(B, 7))
            v = Fr(int(c), q ** 7 * fall(n))
            out.append(("C2.2 (7,10) unital rational witness beta = %s, kappa = %s, integer scale %d: PSD, sum = 10 I, W 1 = c 1" % (be, ka, q), check_unital(A, n) and v < -1 and val in (None, v), "%s = %.6f" % (v, float(v))))
    if which == "upper7":
        # spin 1: (J_k)_ab = -i eps_kab.  A = (3/2)(J_k^2 +- J_k) = 3 * projector on the +-1 eigenvector; A_7 = I.
        # (NOT I +- J_k, which also has sum 6 I but gives W = -17/45.)  2A is a Gaussian-integer matrix, stored as (real, imaginary).
        eps = lambda k, a, b: int((k, a, b) in ((0, 1, 2), (1, 2, 0), (2, 0, 1))) - int((k, a, b) in ((0, 2, 1), (1, 0, 2), (2, 1, 0)))
        I3 = omat([[int(i == j) for j in range(3)] for i in range(3)])
        Z = I3 * 0
        mulg = lambda X, Y: (X[0].dot(Y[0]) - X[1].dot(Y[1]), X[0].dot(Y[1]) + X[1].dot(Y[0]))
        J = [omat([[-eps(k, a, b) for b in range(3)] for a in range(3)]) for k in range(3)]
        A = [(3 * (-J[k].dot(J[k])), 3 * s * J[k]) for k in range(3) for s in (1, -1)] + [(2 * I3, Z)]
        ok = True
        for i, X in enumerate(A):                           # Hermitian and X^2 = lam X with lam = 6 (or X = 2 I): PSD
            ok &= bool((X[0] == X[0].T).all() and (X[1] == -X[1].T).all())
            Y, lam = mulg(X, X), 6 if i < 6 else 2
            ok &= bool((Y[0] == lam * X[0]).all() and (Y[1] == lam * X[1]).all())
        ok &= bool((sum(a[0] for a in A) == 14 * I3).all() and (sum(a[1] for a in A) == Z).all())
        tot = [Z, Z]
        for p in permutations(range(7)):                    # plain brute force, 5040 products
            X = A[p[0]]
            for i in p[1:]:
                X = mulg(X, A[i])
            tot = [tot[0] + X[0], tot[1] + X[1]]
        ok &= bool((80 * tot[0] == 81 * 5040 * 2 ** 7 * I3).all() and (tot[1] == Z).all())
        out.append(("C2.3 (7,7) upper: 3 x 3 spin-1 octahedron (3/2)(J^2 +- J) and I, 2A over Z[i], sum = 7 I, W = (81/80) I_3, all 5040 products", ok, "81/80"))
        # Fano: A_j = v_j v_j^*, v_j = (w^(j f))_f, w = exp(2 pi i/7).  Elements of Z[w] as vectors mod w^7 = 1
        for F in ((0, 1, 3), (1, 2, 4)):
            def cm(X, Y):
                R = [[[0] * 7 for _ in range(3)] for _ in range(3)]
                for a in range(3):
                    for b in range(3):
                        for c in range(3):
                            for s, x in enumerate(X[a][c]):
                                if x:
                                    for t, y in enumerate(Y[c][b]):
                                        R[a][b][(s + t) % 7] += x * y
                return R
            red = lambda v: [x - v[6] for x in v[:6]]       # 1 + w + ... + w^6 = 0
            Aj = [[[[int(t == j * (F[a] - F[b]) % 7) for t in range(7)] for b in range(3)] for a in range(3)] for j in range(7)]
            add = lambda X, Y: [[[p + q for p, q in zip(x, y)] for x, y in zip(r, s)] for r, s in zip(X, Y)]
            ok = all(red(sum(np.array(X[a][b]) for X in Aj).tolist()) == [7 * (a == b), 0, 0, 0, 0, 0] for a in range(3) for b in range(3))
            # A_j = A_j^*, A_j^2 = 3 A_j: PSD
            ok &= all(cm(X, X) == [[[3 * t for t in x] for x in r] for r in X] for X in Aj)
            ok &= all(X[a][b][t] == X[b][a][-t % 7] for X in Aj for a in range(3) for b in range(3) for t in range(7))
            f = {0: None}
            for _ in range(7):
                g = {}
                for S, X in f.items():
                    for i in range(7):
                        if not S >> i & 1:
                            Y = Aj[i] if X is None else cm(X, Aj[i])
                            T = S | 1 << i
                            g[T] = add(g[T], Y) if T in g else Y
                f = g
            W = f[127]
            ok &= all([360 * x for x in red(W[a][b])] == [437 * 5040 * (a == b), 0, 0, 0, 0, 0] for a in range(3) for b in range(3))
            out.append(("C2.3 (7,7) upper: Fano frame %s, entries w^(j(a-b)) in Q(zeta_7), A^2 = 3A, sum = 7 I, W = (437/360) I_3" % (F,), ok, "437/360"))
    if which in ("file7", "file8"):
        n = int(which[-1])
        d = json.load(open(os.path.join(WS, "m7_witness_upper_n%d.json" % n)))
        A = [omat(X) for X in d["integer_matrices"]]
        S, D = sum(A), len(A[0])
        ok = len(A) == n and all((X == X.T).all() and is_psd(X.tolist()) for X in A)
        f = np.array(S.tolist(), dtype=float)
        lam = float(np.linalg.eigvalsh(f)[-1])
        sc = 1 << 20
        hi, lo = Fr(int(lam * sc) + 2, sc), Fr(int(lam * sc) - 1, sc)
        mat = lambda t: [[t * (i == j) - S[i, j] for j in range(D)] for i in range(D)]
        enc = is_pd(mat(hi)) and not is_psd(mat(lo))        # lo <= lambda_max(sum) < hi on all of R^d
        bd = is_psd(mat(Fr(d["sum_bound"])))
        W = W_exact(A, 7)
        ok &= (W == W.T).all()
        wf = np.array((W // 10 ** max(0, len(str(abs(W[0, 0]))) - 15)).tolist(), dtype=float)
        v = np.linalg.eigh(wf)[1][:, -1]
        v = [int(round(x * 10 ** 6)) for x in v]
        qv = lambda u: Fr(int(sum(u[i] * W[i, j] * u[j] for i in range(D) for j in range(D))), sum(x * x for x in u) * fall(n))
        r1 = qv(d["test_vector"]) / (Fr(d["sum_bound"], n)) ** 7
        r2 = qv(v) / (hi / n) ** 7
        rt = qv(v) / (lo / n) ** 7
        out.append(("C2.%d (7,%d) upper file: %d x %d PSD, lambda_max(sum) enclosed on the full space, exact lower bound of lambda_max(W)/lambda_max(sum/n)^7 > 1" % (3 if n == 7 else 4, n, D, D),
                    bool(ok and enc and bd and r1 > 1 and r2 > 1), "stored vector and bound: %.9f; best vector: >= %.9f; lambda_max(sum)/n in [%.9f, %.9f)" % (r1, r2, lo / n, hi / n)))
    return out, {}

# ---------------------------------------------------------------- driver
def call(job):
    f, a = job
    t = time.time()
    try:
        out, extra = globals()[f](a)
    except Exception as e:
        import traceback
        out, extra = [("%s %s raised" % (f, str(a)[:60]), False, traceback.format_exc()[-600:])], {}
    return f, str(a)[:50], out, extra, time.time() - t

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=12)
    ap.add_argument("--out", default=os.path.join(WS, "logs", "m7_r2_details.json"))
    a = ap.parse_args()
    t0 = time.time()
    names = ["L7", "U7", "L6", "U6"]
    jobs = [("task_block", (nm, sh, mk)) for nm in names for mk in (1, 0) for sh in ("1", "0", "2", "11", "3", "21", "111")]
    jobs += [("task_identity", nm) for nm in names] + [("task_characters", N) for N in (10, 9, 8)]
    jobs += [("task_witness", w) for w in ("n10", "rational", "desa", "upper7", "file7", "file8")]
    jobs += [("task_random", ("U7", n)) for n in (9, 10, 11, 12)] + [("task_random", ("L7", n)) for n in (11, 12)]
    checks, blocks, stars, times = [], {}, [], []
    def show(r):
        f, arg, out, extra, t = r
        times.append((round(t, 1), f, arg))
        for nm, ok, det in out:
            checks.append({"check": nm, "ok": bool(ok), "detail": det})
            print("%s  %s%s" % ("ok  " if ok else "FAIL", nm, "  [%s]" % det if det else ""), flush=True)
        if extra.get("kind") == "block":
            blocks[extra["cert"], extra["lab"]] = extra
        if extra.get("kind") == "star":
            stars.append(extra)
    with ProcessPoolExecutor(a.jobs) as ex:
        for r in ex.map(call, jobs):
            show(r)
        jobs2 = []
        for nm in names:
            for mk in (1, 0):
                bl = {sh: blocks.get((nm, label(sh, mk))) for sh in SHAPES}
                if all(bl.values()):
                    jobs2.append(("task_star", (nm, mk, {sh: b["N"] for sh, b in bl.items()})))
                    if nm in ("L7", "U7"):
                        jobs2.append(("task_full", (nm, mk, [(b["Mat"], b["Gat"], b["dim"]) for b in bl.values()])))
        for r in ex.map(call, jobs2):
            show(r)
    def rec(nm, ok, det=""):
        show(("", "", [(nm, ok, det)], {}, 0))
    # completeness: sum of multiplicity * dimension = number of words, as polynomials in N
    for mk in (0, 1):
        tot, wc = [], []
        for sh in SHAPES:
            tot = padd(tot, pscale(dimpoly(sh, mk), len(features(sh, mk))))
        for l in range(4):
            wc = padd(wc, [0] * l + [1])
        rec("C1.2 K_%d completeness: sum multiplicity * dim = 1 + n + n^2 + n^3 identically" % mk, padd(tot, pscale(wc, -1)) == [], str([len(features(sh, mk)) for sh in SHAPES]))
    for nm, n in (("L7", 10), ("U7", 8)):
        bad = [lab for (c, lab), b in blocks.items() if c == nm and not b["info"]["pd_below_n0"]]
        rec("C1.4 %s control: kernel NOT PSD at n = %d (exact)" % (nm, n), len(bad) > 0, ", ".join(sorted(bad)))
    rec("all tasks reported", len(blocks) == 56 and len(stars) == 8, "%d blocks, %d star systems" % (len(blocks), len(stars)))
    nrun = len(checks)
    rec("number of checks run", nrun == EXPECTED, "%d" % nrun)
    nf = sum(not c["ok"] for c in checks)
    print("checks: %d, failed: %d, %.1f s" % (len(checks), nf, time.time() - t0))
    json.dump({"checks": checks, "failed": nf, "seconds": round(time.time() - t0, 1), "stars": stars,
               "blocks": {"%s:%s" % k: b["info"] for k, b in blocks.items()}, "slowest": sorted(times, reverse=True)[:12]}, open(a.out, "w"), indent=1, default=str)
    return 1 if nf else 0

if __name__ == "__main__":
    sys.exit(main())
