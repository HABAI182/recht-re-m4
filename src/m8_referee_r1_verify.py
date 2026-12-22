"""Independent hostile referee (round 1) for the m = 8 thresholds.

Standalone: stdlib + numpy + sympy only, nothing imported or copied from this repository.
Inputs are read-only JSON files in workspace/.  Exit code 0 iff every check passes.

Conventions checked here
  A_1..A_n PSD, A_0 = I - sum A_i PSD, x = 1/n,
  W = n^8/(n)_8 * sum over distinct (i1..i8) of A_i1 ... A_i8,
  I + s W = sum K0(u,v) u^* A_0 v + sum_k sum K1^(k)(u,v) u^* A_k v   (s=+1: L, s=-1: U),
  u = (u1,u2,..) stands for A_u1 A_u2 ..., so u^* X v is the word ... u2 u1 X v1 v2 ...
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import itertools
import json
import math
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Fr

import numpy as np
import sympy as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WS = os.path.join(ROOT, "workspace")
T0 = time.time()
RESULTS = []


def check(name, ok, **info):
    ok = bool(ok)
    RESULTS.append(dict(name=name, ok=ok, **info))
    tail = " ".join(f"{k}={v}" for k, v in info.items())
    print(f"[{time.time()-T0:7.1f}s] {'PASS' if ok else 'FAIL'} {name} {tail[:300]}", flush=True)
    return ok


# ------------------------------------------------------------------ polynomials (int lists, low first)
def padd(p, q, c=1):
    if len(p) < len(q):
        p = p + [0] * (len(q) - len(p))
    else:
        p = list(p)
    for i, a in enumerate(q):
        p[i] += c * a
    return p


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                r[i + j] += a * b
    return r


def pzero(p):
    return not any(p)


def peval(p, x):
    r = 0
    for a in reversed(p):
        r = r * x + a
    return r


# ------------------------------------------------------------------ certificate loading
# A type is (c, p): c letters different from k, p = position of k in the word or -1.
TYPES = {"A0": [(c, -1) for c in range(5)],
         "Ak": [(c, -1) for c in range(5)] + [(c, p) for c in range(4) for p in range(c + 1)]}


def matchings(a, b):
    for s in range(min(a, b) + 1):
        for I in itertools.combinations(range(a), s):
            for J in itertools.permutations(range(b), s):
                yield frozenset(zip(I, J))


def orbit(u, v, k):
    """orbit key of a pair of injective words; k = marked letter or None"""
    pu = u.index(k) if k is not None and k in u else -1
    pv = v.index(k) if k is not None and k in v else -1
    uu = [a for a in u if k is None or a != k]
    vv = [a for a in v if k is None or a != k]
    M = frozenset((i, j) for i, a in enumerate(uu) for j, b in enumerate(vv) if a == b)
    return (len(uu), pu), (len(vv), pv), M


class Cert:
    def __init__(self, side):
        self.side = side
        raw = json.load(open(os.path.join(WS, f"m8_p0_uniform_cert_{side}.json")))
        self.raw = raw
        self.n0 = raw["n0"]
        self.e = raw["e"]
        ents = [(e["X"], tuple(e["u"]), tuple(e["v"]), [Fr(t) for t in e["num"]]) for e in raw["kernel"]]
        self.D = math.lcm(*[t.denominator for e in ents for t in e[3]])
        self.K = {"A0": {}, "Ak": {}}
        self.bad = []
        for X, u, v, num in ents:
            if X not in self.K or len(set(u)) != len(u) or len(set(v)) != len(v) or max(len(u), len(v)) > 4:
                self.bad.append((X, u, v))
                continue
            if X == "A0" and "k" in u + v:
                self.bad.append((X, u, v))
                continue
            key = orbit(u, v, "k" if X == "Ak" else None)
            rev = (key[1], key[0], frozenset((j, i) for i, j in key[2]))
            if key in self.K[X] or rev in self.K[X]:
                self.bad.append(("dup", X, u, v))
            p = [int(t * self.D) for t in num]
            self.K[X][key] = p
            self.K[X][rev] = p
        den = [1]
        for j, m in enumerate(self.e):
            for _ in range(m):
                den = pmul(den, [1, -j])
        self.den = den

    def denval(self, x):
        return peval(self.den, x)

    def value_table(self, X, x):
        d = self.D * self.denval(x)
        return {key: Fr(peval(p, x)) / d for key, p in self.K[X].items()}


# ------------------------------------------------------------------ Audit 1.2: word identity
def rgs(L):
    """all words of length L up to renaming of letters"""
    def go(w, m):
        if len(w) == L:
            yield tuple(w)
            return
        for a in range(m + 1):
            yield from go(w + [a], max(m, a + 1))
    yield from go([], 0)


def canon(w):
    d = {}
    return tuple(d.setdefault(a, len(d)) for a in w)


def inj(w):
    return len(set(w)) == len(w)


ALLWORDS = [w for L in range(10) for w in rgs(L)]


def rhs_by_splitting(K):
    """coefficient of every word of length <= 9 (numerator over D*den), by cutting the word"""
    out, nsplit = {}, {}
    for w in ALLWORDS:
        L = len(w)
        acc, cnt = [0], 0
        for i in range(max(0, L - 4), min(4, L) + 1):       # w = rev(u) v, the "I" of A_0
            u, v = w[:i][::-1], w[i:]
            if inj(u) and inj(v):
                acc = padd(acc, K["A0"][orbit(u, v, None)])
                cnt += 1
        for i in range(max(0, L - 5), min(4, L - 1) + 1):   # w = rev(u) a v
            u, a, v = w[:i][::-1], w[i], w[i + 1:]
            if inj(u) and inj(v):
                acc = padd(acc, K["A0"][orbit(u, v, None)], -1)
                acc = padd(acc, K["Ak"][orbit(u, v, a)])
                cnt += 1
        out[w] = acc
        nsplit[w] = cnt
    return out, nsplit


def rhs_by_expansion(K):
    """same coefficients by multiplying out P0 x P0 for concrete representative pairs"""
    out = {}
    npairs = 0
    for a in range(5):
        for b in range(5):
            for M in matchings(a, b):
                u = tuple(range(a))
                m = {j: i for i, j in M}
                fresh = itertools.count(a)
                v = tuple(m[j] if j in m else next(fresh) for j in range(b))
                npairs += 1
                k0 = K["A0"][orbit(u, v, None)]
                w = canon(u[::-1] + v)
                out[w] = padd(out.get(w, [0]), k0)
                top = max(u + v, default=-1) + 1
                for mid in range(top + 1):
                    w = canon(u[::-1] + (mid,) + v)
                    t = padd(K["Ak"][orbit(u, v, mid)], k0, -1)
                    out[w] = padd(out.get(w, [0]), t)
    return out, npairs


def residuals(cert, coeffs, sgn):
    """number of nonzero residual words against I + sgn*W ; W-coefficient is 1/prod(1-jx), j<8"""
    full = [1]
    for j in range(8):
        full = pmul(full, [1, -j])
    bad = []
    for w in ALLWORDS:
        r = pmul(coeffs.get(w, [0]), full)
        if len(w) == 0:
            r = padd(r, pmul(cert.den, full), -cert.D)
        if len(w) == 8 and inj(w):
            r = padd(r, cert.den, -sgn * cert.D)
        if not pzero(r):
            bad.append(w)
    return bad


def audit_identity(cert):
    s = cert.side
    sgn = 1 if s == "L" else -1
    need = {X: sum(1 for ta in TYPES[X] for tb in TYPES[X] for _ in matchings(ta[0], tb[0])) for X in TYPES}
    keys = {X: {(ta, tb, M) for ta in TYPES[X] for tb in TYPES[X] for M in matchings(ta[0], tb[0])} for X in TYPES}
    check(f"{s}: kernel entries legal, no duplicate, every orbit present",
          not cert.bad and all(set(cert.K[X]) == keys[X] and len(keys[X]) == need[X] for X in TYPES),
          stored=len(cert.raw["kernel"]), ordered_orbits_K0=need["A0"], ordered_orbits_K1=need["Ak"])
    c1, ns = rhs_by_splitting(cert.K)
    c2, npairs = rhs_by_expansion(cert.K)
    reach = {w for w in ALLWORDS if ns[w]}
    check(f"{s}: reachable words: splitting and expansion give the same set and coefficients",
          reach == set(c2) and all(pzero(padd(c1[w], c2[w], -1)) for w in reach),
          pairs=npairs, reachable=len(reach),
          up_to_reversal=len({min(w, canon(w[::-1])) for w in reach}),
          by_length={L: sum(len(w) == L for w in reach) for L in range(10)})
    # independent count of the reachable words of length 8, 9 straight from the definition
    cnt8 = sum(1 for w in rgs(8) if inj(w[:4]) and inj(w[4:]) or inj(w[:4]) and inj(w[5:]) or inj(w[:3]) and inj(w[4:]))
    cnt9 = sum(1 for w in rgs(9) if inj(w[:4]) and inj(w[5:]))
    check(f"{s}: no length-8 or length-9 word pattern missed",
          cnt8 == sum(len(w) == 8 for w in reach) and cnt9 == sum(len(w) == 9 for w in reach), len8=cnt8, len9=cnt9)
    bad = residuals(cert, c1, sgn)
    check(f"{s}: zero residual on all word patterns of length <= 9", not bad,
          patterns=len(ALLWORDS), nonzero=len(bad))
    # negative controls
    bad = residuals(cert, c1, -sgn)
    check(f"{s}: control: wrong sign rejected", len(bad) == 1 and bad[0] == tuple(range(8)), nonzero=len(bad))
    # the identity is linear in the kernel: every single stored orbit must move some coefficient
    dead = 0
    seen = set()
    for X in TYPES:
        for key in cert.K[X]:
            rev = (key[1], key[0], frozenset((j, i) for i, j in key[2]))
            if (X, rev) in seen:
                continue
            seen.add((X, key))
            touched = {}
            for (ta, tb, M) in {key, rev}:
                u = [("u", i) for i in range(ta[0])]
                m = {j: i for i, j in M}
                v = [("u", m[j]) if j in m else ("v", j) for j in range(tb[0])]
                if ta[1] >= 0:
                    u.insert(ta[1], "k")
                if tb[1] >= 0:
                    v.insert(tb[1], "k")
                words = [(tuple(u[::-1] + ["k"] + v), 1)] if X == "Ak" else \
                    [(tuple(u[::-1] + v), 1)] + [(tuple(u[::-1] + [z] + v), -1) for z in ["new"] + list(dict.fromkeys(u + v))]
                for w, c in words:
                    w = canon(w)
                    touched[w] = touched.get(w, 0) + c
            dead += not any(touched.values())
    check(f"{s}: control: changing any single stored entry breaks the identity", dead == 0, entries=len(seen))
    X, key = "Ak", ((2, 0), (3, -1), frozenset({(0, 1)}))
    old = cert.K[X][key]
    rev = (key[1], key[0], frozenset((j, i) for i, j in key[2]))
    cert.K[X][key] = cert.K[X][rev] = padd(old, [1])
    bad = residuals(cert, rhs_by_splitting(cert.K)[0], sgn)
    cert.K[X][key] = cert.K[X][rev] = old
    check(f"{s}: control: entry tampered by 1/{cert.D} rejected", len(bad) > 0, nonzero=len(bad))


# ------------------------------------------------------------------ Audit 1.3: concrete matrices
def distinct_sum_dp(A, m):
    """sum over distinct (i1..im) of A_i1...A_im : f(S) = sum_{i in S} A_i f(S - i)"""
    n, d = len(A), A.shape[1]
    f = {0: np.eye(d, dtype=A.dtype)}
    for _ in range(m):
        g = {}
        for S, M in f.items():
            for i in range(n):
                if not S >> i & 1:
                    T = S | 1 << i
                    g[T] = g.get(T, 0) + A[i] @ M
        f = g
    return sum(f.values())


def distinct_sum_brute(A, m):
    tot = 0
    for w in itertools.permutations(range(len(A)), m):
        P = A[w[0]]
        for i in w[1:]:
            P = P @ A[i]
        tot = tot + P
    return tot


def random_tuple(rng, n, d, slack):
    B = []
    for i in range(n + 1):
        r = rng.integers(1, d + 1)
        G = rng.normal(size=(d, r)) + 1j * rng.normal(size=(d, r))
        B.append(G @ G.conj().T * rng.uniform(0.2, 2))
    # A_0 must be 0 or strictly positive definite (a random low-rank A_0 would be neither)
    B[0] = B[0] + np.eye(d) if slack else np.zeros((d, d), complex)
    S = sum(B)
    w, Q = np.linalg.eigh(S)
    R = (Q / np.sqrt(w)) @ Q.conj().T
    B = [R @ M @ R for M in B]
    A = np.array(B[1:])
    A = (A + A.conj().transpose(0, 2, 1)) / 2
    return np.eye(d) - A.sum(0), A


def word_tensor(A, letters, typ, k):
    """T[l1,..,lc] = matrix of the word (l's with k inserted at p); zero if letters repeat"""
    c, p = typ
    d = A.shape[1]
    N = len(letters)
    L = A[letters]
    factors = [L] * c
    T = np.eye(d, dtype=complex)
    pos = 0
    for q in range(c + (p >= 0)):
        if q == p:
            T = T @ A[k]
        else:
            T = np.einsum("...ab,lbc->...lac", T, factors[pos], optimize=True)
            pos += 1
    if c >= 2:
        mask = np.ones((N,) * c, bool)
        g = np.indices((N,) * c)
        for i, j in itertools.combinations(range(c), 2):
            mask &= g[i] != g[j]
        T = T * mask[..., None, None]
    return T


def mobius(tab):
    """kappa with K(M) = sum_{M' subset M} kappa(M')"""
    out = {}
    for (ta, tb, M) in tab:
        L = list(M)
        t = 0
        for r in range(len(L) + 1):
            for S in itertools.combinations(L, r):
                t += (-1) ** (len(L) - r) * tab[(ta, tb, frozenset(S))]
        out[(ta, tb, M)] = t
    return out


def kernel_sum_fast(A, X, letters, k, types, kappa):
    """sum K(u,v) u^* X v ; pairs constrained to agree on M are summed by contraction"""
    d = A.shape[1]
    T = {t: word_tensor(A, letters, t, k) for t in types}
    cache = {}

    def part(t, keep):
        if (t, keep) not in cache:
            c = t[0]
            Z = T[t].sum(axis=tuple(i for i in range(c) if i not in keep))
            order = sorted(keep)
            Z = Z.transpose([order.index(i) for i in keep] + [len(keep), len(keep) + 1])
            cache[(t, keep)] = Z.reshape(-1, d, d)
        return cache[(t, keep)]
    tot = np.zeros((d, d), complex)
    for (ta, tb, M), c in kappa.items():
        if c == 0:
            continue
        P = sorted(M)
        U = part(ta, tuple(i for i, _ in P))
        V = part(tb, tuple(j for _, j in P))
        XV = np.matmul(X, V)
        tot += float(c) * np.einsum("tba,tbc->ac", U.conj(), XV, optimize=True)
    return tot


def words_of_type(N, c):
    return np.array(list(itertools.permutations(range(N), c)), dtype=np.int8).reshape(math.perm(N, c), c)


def dense_block(N, ta, tb, tab, rows=slice(None), W=None):
    """K(u,v) for all words u of type ta (rows slice) and v of type tb"""
    wa, wb = W[ta[0]][rows], W[tb[0]]
    code = np.zeros((len(wa), len(wb)), np.int32)
    for i in range(ta[0]):
        for j in range(tb[0]):
            code += (wa[:, i, None] == wb[None, :, j]).astype(np.int32) << (4 * i + j)
    lut = np.full(1 << 16, np.nan)
    for M in matchings(ta[0], tb[0]):
        lut[sum(1 << (4 * i + j) for i, j in M)] = float(tab[(ta, tb, M)])
    return lut[code]


def kernel_sum_brute(A, Xs, letter_lists, ks, types, tab):
    """literal double sum over all pairs of words, for several (X, k) at once"""
    d = A.shape[1]
    N = len(letter_lists[0])
    W = {c: words_of_type(N, c) for c in range(5)}
    vec = {}
    for t in types:
        idx = tuple(W[t[0]].T.astype(int))
        Vs = []
        for letters, k in zip(letter_lists, ks):
            T = word_tensor(A, letters, t, k)
            Vs.append(T[idx] if t[0] else T.reshape(1, d, d))
        vec[t] = np.stack(Vs, 1)            # words, copies, d, d
    tot = np.zeros((d, d), complex)
    for ta in types:
        for tb in types:
            n_a = len(W[ta[0]])
            R = vec[tb].reshape(len(vec[tb]), -1)
            for lo in range(0, n_a, 1500):
                B = dense_block(N, ta, tb, tab, slice(lo, lo + 1500), W)
                Y = (B @ R.real + 1j * (B @ R.imag)).reshape(-1, len(Xs), d, d)
                U = vec[ta][lo:lo + 1500]
                for q, X in enumerate(Xs):
                    tot += np.einsum("tba,bc,tce->ae", U[:, q].conj(), X, Y[:, q], optimize=True)
    return tot


def rhs_matrix(cert, A0, A, brute=False):
    n = len(A)
    x = Fr(1, n)
    t0, t1 = cert.value_table("A0", x), cert.value_table("Ak", x)
    allL = list(range(n))
    rest = [[i for i in allL if i != k] for k in allL]
    if brute:
        return (kernel_sum_brute(A, [A0], [allL], [None], TYPES["A0"], t0)
                + kernel_sum_brute(A, list(A), rest, allL, TYPES["Ak"], t1))
    k0, k1 = mobius(t0), mobius(t1)
    R = kernel_sum_fast(A, A0, allL, None, TYPES["A0"], k0)
    for k in allL:
        R = R + kernel_sum_fast(A, A[k], rest[k], k, TYPES["Ak"], k1)
    return R


def audit_dp():
    rng = np.random.default_rng(20261222)
    for n, m, d in ((8, 8, 2), (7, 5, 3)):
        _, A = random_tuple(rng, n, d, True)
        a, b = distinct_sum_dp(A, m), distinct_sum_brute(A, m)
        check(f"subset DP = brute force over all injective words, n={n} m={m} d={d}",
              np.abs(a - b).max() < 1e-12 * max(1, np.abs(b).max()), words=math.perm(n, m), diff=float(np.abs(a - b).max()))


MATRIX_JOBS = [("U", 9, 2, True, True), ("L", 9, 3, False, True), ("U", 11, 2, True, True), ("L", 11, 2, False, True)]
MATRIX_JOBS += [("U", n, d, sl, False) for n in (11, 12) for d in (2, 3) for sl in (False, True)]
MATRIX_JOBS += [("L", n, d, sl, False) for n in (14, 15) for d in (2, 3) for sl in (False, True)]


def audit_matrix_job(certs, idx):
    rng = np.random.default_rng([20261222, idx])
    for s, n, d, slack, brute in [MATRIX_JOBS[idx]]:
        A0, A = random_tuple(rng, n, d, slack)
        W = distinct_sum_dp(A, 8) * (n ** 8 / math.perm(n, 8))
        lhs = np.eye(d) + (1 if s == "L" else -1) * W
        R = rhs_matrix(certs[s], A0, A, brute)
        res = float(np.abs(lhs - R).max())
        lam = float(np.linalg.eigvalsh((R + R.conj().T) / 2)[0])
        ok = res < 1e-12
        info = {}
        if brute:
            Rf = rhs_matrix(certs[s], A0, A)
            info["fast_vs_brute"] = float(np.abs(R - Rf).max())
            ok &= info["fast_vs_brute"] < 1e-12
        if n >= certs[s].n0:
            ok &= lam > 0
        a0 = float(np.linalg.eigvalsh(A0)[0])
        ok &= (a0 > 1e-3) if slack else abs(a0) < 1e-12
        check(f"{s}: random PSD tuple n={n} d={d} A0{'>0' if slack else '=0'} {'brute' if brute else 'contraction'}",
              ok, residual=res, lam_min=round(lam, 6), **info)


# ------------------------------------------------------------------ Audit 2: isotypic blocks
# H_r = functions on injective r-tuples with all marginals 0.  A lift (type, I) sends f to f(w_I).
# K = sum_M kappa(M) L_A L_B^T with M = (A,B).  L_B^T L_J g is computed from zero marginals.
SHAPES = [(), (1,), (2,), (1, 1), (3,), (2, 1), (1, 1, 1), (4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]
MULT0 = [5, 10, 10, 10, 5, 10, 5, 1, 3, 2, 3, 1]
MULT1 = [15, 30, 25, 25, 9, 18, 9, 1, 3, 2, 3, 1]


def name(mu):
    return "".join(map(str, mu)) or "0"


def sign(p):
    return (-1) ** sum(p[i] > p[j] for i, j in itertools.combinations(range(len(p)), 2))


def form_matrix(mu, p):
    """<b_i, rho(p) b_j> for an invariant form on the irreducible S_r-module of shape mu"""
    r = sum(mu)
    if len(mu) <= 1:
        return [[1]]
    if mu == (1,) * r:
        return [[sign(p)]]
    if mu == (2, 2):
        pr = [frozenset({frozenset({0, 1}), frozenset({2, 3})}), frozenset({frozenset({0, 2}), frozenset({1, 3})}),
              frozenset({frozenset({0, 3}), frozenset({1, 2})})]
        q = [pr.index(frozenset(frozenset(p[i] for i in b) for b in P)) for P in pr]
        tw = 1
    else:                                   # (2,1), (3,1), (2,1,1) = sign * (3,1)
        q, tw = list(p), sign(p) if mu == (2, 1, 1) else 1
    h = len(q)
    out = []
    for i in range(h - 1):
        bi = {i: 1, h - 1: -1}
        out.append([tw * (bi.get(q[j], 0) - bi.get(q[h - 1], 0)) for j in range(h - 1)])
    return out


def lower_lift(B, J, b):
    """L_B^T L_J g(t) = sgn * ff(N - U, b - U) * sum_sigma g(t o sigma), U = |B u J|"""
    JB = [j for j in J if j not in B]
    BJ = [i for i in B if i not in J]
    U = len(B) + len(JB)
    sig = []
    for im in itertools.permutations(BJ, len(JB)):
        tau = dict(zip(JB, im))
        sig.append(tuple(B.index(tau.get(j, j)) for j in J))
    return U, (-1) ** len(JB), sig


_FF = {}


def ffpoly(U, q, delta):
    """x^q * (N-U)(N-U-1)...(q factors), N = n - delta, as polynomial in x = 1/n"""
    if (U, q, delta) not in _FF:
        p = [1]
        for i in range(q):
            p = pmul(p, [1, -(U + i + delta)])
        _FF[(U, q, delta)] = p
    return _FF[(U, q, delta)]


_GEO = {}


def geometry(a, b, I, J, M, delta):
    """{pi: poly} with x^(a+b-2r) <L_I f, L_A L_B^T L_J g> = sum_pi poly(x) <f, g o pi>"""
    key = (a, b, I, J, M, delta)
    if key in _GEO:
        return _GEO[key]
    r = len(I)
    P = sorted(M)
    A, B = tuple(i for i, _ in P), tuple(j for _, j in P)
    s = len(P)
    out = {}
    U1, s1, S1 = lower_lift(A, I, a)
    U2, s2, S2 = lower_lift(B, J, b)
    for g1 in S1:
        for g2 in S2:
            U3, s3, S3 = lower_lift(g1, g2, s)
            if not S3:
                continue
            p = pmul(pmul(ffpoly(U1, a - U1, delta), ffpoly(U2, b - U2, delta)), ffpoly(U3, s - U3, delta))
            pw = (a + b - 2 * r) - (a - U1) - (b - U2) - (s - U3)
            assert pw >= 0
            p = [0] * pw + [s1 * s2 * s3 * c for c in p]
            for pi in S3:
                out[pi] = padd(out.get(pi, [0]), p)
    _GEO[key] = out
    return out


def build_blocks(K, types, delta):
    """{mu: (row labels, 3d object array coef[deg][i][j])}, polynomial in x, rows scaled by x^(c-r)"""
    kap = {}
    for (ta, tb, M) in K:
        L = list(M)
        t = [0]
        for q in range(len(L) + 1):
            for S in itertools.combinations(L, q):
                t = padd(t, K[(ta, tb, frozenset(S))], (-1) ** (len(L) - q))
        kap[(ta, tb, M)] = t
    blocks = {}
    for r in range(5):
        lifts = [(t, I) for t in types for I in itertools.combinations(range(t[0]), r)]
        E = {}
        for i, (ta, I) in enumerate(lifts):
            for j, (tb, J) in enumerate(lifts):
                if j < i:
                    continue
                acc = {}
                for M in matchings(ta[0], tb[0]):
                    if len(M) < r:
                        continue
                    kp = kap[(ta, tb, M)]
                    if pzero(kp):
                        continue
                    for pi, p in geometry(ta[0], tb[0], I, J, M, delta).items():
                        acc[pi] = padd(acc.get(pi, [0]), pmul(kp, p))
                E[(i, j)] = acc
        for mu in SHAPES:
            if sum(mu) != r:
                continue
            fm = {p: form_matrix(mu, p) for p in itertools.permutations(range(r))}
            f = len(fm[tuple(range(r))])
            deg = max((len(p) for acc in E.values() for p in acc.values()), default=1)
            C = np.zeros((deg, f * len(lifts), f * len(lifts)), dtype=object)
            for (i, j), acc in E.items():
                for pi, p in acc.items():
                    for a in range(f):
                        for b in range(f):
                            c = fm[pi][a][b]
                            if c:
                                for q, z in enumerate(p):
                                    C[q, f * i + a, f * j + b] += c * z
                                    if i != j:
                                        C[q, f * j + b, f * i + a] += c * z
            while len(C) > 1 and not C[-1].any():
                C = C[:-1]
            blocks[mu] = ([(t, I, a) for t, I in lifts for a in range(f)], C)
    return blocks


def bareiss(M):
    """leading principal minors of an integer symmetric matrix; stops at the first one <= 0"""
    A = M.copy()
    n = len(A)
    prev, mins = 1, []
    for k in range(n):
        p = A[k, k]
        mins.append(p)
        if p <= 0:
            return mins, False
        if k + 1 < n:
            c = A[k + 1:, k].copy()
            A[k + 1:, k + 1:] = (A[k + 1:, k + 1:] * p - np.multiply.outer(c, c)) // prev
        prev = p
    return mins, True


def pivots(mins):
    return [Fr(int(b), int(a)) for a, b in zip([1] + mins[:-1], mins)]


def bernstein(C, lo, hi):
    """integer Bernstein coefficient matrices (common positive factor) of sum C_i x^i on [lo,hi]"""
    D = len(C) - 1
    r = math.lcm(lo.denominator, hi.denominator)
    p, q = int(lo * r), int((hi - lo) * r)
    # x = (p + q t)/r ; r^D P(x) = sum_i C_i r^(D-i) (p+qt)^i = sum_j t^j Q_j
    Q = [0] * (D + 1)
    for i in range(D + 1):
        for j in range(i + 1):
            c = math.comb(i, j) * p ** (i - j) * q ** j * r ** (D - i)
            if c:
                Q[j] = Q[j] + C[i] * c
    lc = math.lcm(*[math.comb(D, i) for i in range(D + 1)])
    zero = C[0] * 0
    return [sum((Q[i] * (math.comb(j, i) * (lc // math.comb(D, i))) for i in range(j + 1)), zero) for j in range(D + 1)]


def certify_pd(C, lo, hi, depth=9):
    """adaptive subdivision; returns list of (lo, hi, number of pivots) or None"""
    ok, np_ = True, 0
    for B in bernstein(C, lo, hi):
        g = math.gcd(*[int(z) for z in B.ravel()]) or 1
        mins, ok = bareiss(B // g)
        if not ok:
            break
        pv = pivots(mins)
        np_ += len(pv)
        assert all(z > 0 for z in pv)
    if ok:
        return [(lo, hi, np_)]
    if depth == 0:
        return None
    mid = (lo + hi) / 2
    a = certify_pd(C, lo, mid, depth - 1)
    b = a and certify_pd(C, mid, hi, depth - 1)
    return a + b if b else None


def value_at(C, x):
    """integer multiple (positive factor) of the matrix at rational x"""
    D = len(C) - 1
    return sum(C[i] * (x.numerator ** i * x.denominator ** (D - i)) for i in range(D + 1))


def hook_dim(mu, N):
    """dim S^(N-|mu|, mu) as a polynomial in N: N!/hooks, first row product cancelled"""
    r = sum(mu)
    col = [sum(1 for m in mu if m > j) for j in range(mu[0] if mu else 0)]
    hk = 1
    for i, m in enumerate(mu):
        for j in range(m):
            hk *= (m - j - 1) + (col[j] - i - 1) + 1
    # first-row hooks: cells j < mu_1 have hook N-r-j+col[j]; the remaining ones give (N-r-mu_1)!
    m1 = mu[0] if mu else 0
    num = sp.Integer(1) * sp.prod([N - i for i in range(r + m1)])
    den = sp.Integer(hk) * sp.prod([N - r - j + col[j] for j in range(m1)])
    return sp.cancel(num / den)


def audit_isotypic():
    N = sp.symbols("N")
    P0 = lambda n: sum(sp.ff(n, c) for c in range(5))
    for lab, mult, types, tot in (("K0", MULT0, TYPES["A0"], P0(N)), ("K1", MULT1, TYPES["Ak"], P0(N + 1))):
        dims = [hook_dim(mu, N) for mu in SHAPES]
        # multiplicities from Pieri: C(c,r) f^mu for every copy of the words with c free letters
        calc = [sum(math.comb(t[0], sum(mu)) for t in types) * len(form_matrix(mu, tuple(range(sum(mu))))) for mu in SHAPES]
        diff = sp.expand(sp.expand_func(tot) - sum(m * d for m, d in zip(mult, dims)))
        check(f"{lab}: 12 shapes, multiplicities, sum mult*dim = |P0| identically in N", calc == mult and diff == 0,
              mult=calc, diff=diff)
        check(f"{lab}: all 12 shapes are partitions and dims are positive for N = 8..60",
              all(8 - sum(mu) >= (mu[0] if mu else 0) for mu in SHAPES)
              and all(d.subs(N, k) > 0 and d.subs(N, k).is_integer for d in dims for k in range(8, 61)))
    # lifts are linearly independent for every N >= 8: Gram matrix per word length
    for c in range(5):
        tt = [(c, -1)]
        K = {(tt[0], tt[0], M): [1 if M == frozenset((i, i) for i in range(c)) else 0] for M in matchings(c, c)}
        bl = build_blocks(K, tt, 0)
        good, npv = True, 0
        for mu, (lab, C) in bl.items():
            if not lab:
                continue
            sh = c - sum(mu)
            good &= not any(C[i].any() for i in range(sh))      # factor x^(c-r) divides
            res = certify_pd(C[sh:], Fr(0), Fr(1, 8))
            good &= res is not None
            npv += sum(z[2] for z in res or [])
        check(f"lifts of harmonic functions independent in words of length {c}, all N >= 8", good, pivots=npv)


SPECTRAL_JOBS = (("A0", 8, "random"), ("Ak", 9, "random"), ("A0", 9, "certU"))


def spectral_selftest(certs, idx):
    """full dense kernels at small n against the blocks: eigenvalues with multiplicity dim S^lambda"""
    rng = np.random.default_rng(5)
    Nsym = sp.symbols("N")
    for X, n, src in [SPECTRAL_JOBS[idx]]:
        delta = 0 if X == "A0" else 1
        types, N = TYPES[X], n - delta
        if src == "random":
            K = {}
            for ta in types:
                for tb in types:
                    for M in matchings(ta[0], tb[0]):
                        rev = (tb, ta, frozenset((j, i) for i, j in M))
                        K[(ta, tb, M)] = K[rev] if rev in K else [int(rng.integers(-50, 51))]
        else:
            K = certs["U"].K[X]
        x = Fr(1, n)
        tab = {k: float(Fr(peval(p, x))) for k, p in K.items()}
        W = {c: words_of_type(N, c) for c in range(5)}
        big = np.block([[dense_block(N, ta, tb, tab, W=W) for tb in types] for ta in types])
        full = np.sort(np.linalg.eigvalsh(big))
        ident = {(ta, tb, M): [int(ta == tb and M == frozenset((i, i) for i in range(ta[0])))]
                 for ta in types for tb in types for M in matchings(ta[0], tb[0])}
        bK, bI = build_blocks(K, types, delta), build_blocks(ident, types, delta)
        ev = []
        for mu in SHAPES:
            def at(C):
                return np.array([[float(z) for z in row] for row in sum(C[i] * x ** i for i in range(len(C)))])
            G, B = at(bI[mu][1]), at(bK[mu][1])
            Li = np.linalg.inv(np.linalg.cholesky(G))
            dim = int(hook_dim(mu, Nsym).subs(Nsym, N))
            ev += list(np.linalg.eigvalsh(Li @ B @ Li.T)) * dim
        ev = np.sort(ev)
        scale = np.abs(full).max()
        ok = len(ev) == len(full) and np.abs(ev - full).max() < 1e-9 * scale
        check(f"{X}: 12 blocks reproduce the whole spectrum of the dense kernel, n={n} ({src})", ok,
              size=len(full), rel_err=float(np.abs(ev - full).max() / scale) if len(ev) == len(full) else None)


def denominators_positive(cert):
    # n^sum(e) den = prod (n-j)^e_j ; in s = n - n0 every factor is s + (n0 - j)
    p = [1]
    for j, m in enumerate(cert.e):
        for _ in range(m):
            p = pmul(p, [cert.n0 - j, 1])
    return all(c > 0 for c in p), p


def audit_positivity(cert):
    s, n0 = cert.side, cert.n0
    ok, p = denominators_positive(cert)
    check(f"{s}: denominator positive for n >= {n0} (all coefficients in n-{n0} positive)", ok, coeffs=p)
    total = 0
    sizes = {}
    for X in ("A0", "Ak"):
        bl = build_blocks(cert.K[X], TYPES[X], 0 if X == "A0" else 1)
        cert_blocks = {}
        for mu, want in zip(SHAPES, MULT0 if X == "A0" else MULT1):
            lab, C = bl[mu]
            nm = f"{X}_{name(mu)}"
            assert len(lab) == want
            extra = {}
            if s == "U" and X == "Ak" and mu == ():
                # word w of type (c,p) has y_w = n^-(c + [p>=0]); rows carry x^c, so the coordinate is x^[p>=0]
                y = [[1] if t[1] < 0 else [0, 1] for t, _, _ in lab]
                null = True
                for i in range(len(lab)):
                    acc = [0]
                    for j in range(len(lab)):
                        acc = padd(acc, pmul([int(C[q, i, j]) for q in range(len(C))], y[j]))
                    null &= pzero(acc)
                check("U: Ak_0 annihilates y_w = n^-|w| identically in 1/n", null, rows=len(lab))
                assert lab[0][0] == (0, -1)             # empty word, y = 1: may be deleted
                C = C[:, 1:, 1:]
                extra["deflated"] = "row of the empty word"
            sizes[nm] = C.shape[1]
            res = certify_pd(C, Fr(0), Fr(1, n0))
            good = res is not None
            if good:
                gaps = [a[1] != b[0] for a, b in zip(res, res[1:])]
                good = res[0][0] == 0 and res[-1][1] == Fr(1, n0) and not any(gaps)
                total += sum(z[2] for z in res)
            check(f"{s}: {nm} positive definite on 0 <= 1/n <= 1/{n0}", good, size=C.shape[1], degree=len(C) - 1,
                  subintervals=len(res or []), pivots=sum(z[2] for z in res or []), **extra)
            cert_blocks[mu] = C
        cert_blocks_all.setdefault(s, {})[X] = cert_blocks
    rep = {k: v["size"] for k, v in cert.raw["psd"].items()}
    check(f"{s}: block list equals the one in the file", rep == sizes, blocks=len(sizes), total_positive_pivots=total)
    # negative controls
    bad = []
    for X in ("A0", "Ak"):
        for mu, C in cert_blocks_all[s][X].items():
            mins, ok = bareiss(value_at(C, Fr(1, n0 - 1)))
            if not ok and mins[-1] < 0:
                bad.append(f"{X}_{name(mu)}")
    check(f"{s}: control: kernel not PSD at n = {n0-1} (negative leading minor)", bool(bad), blocks=bad)
    C = cert_blocks_all[s]["Ak"][(1,)].copy()
    C = -C
    check(f"{s}: control: negated block rejected", certify_pd(C, Fr(0), Fr(1, n0), 1) is None)
    K = dict(cert.K["Ak"])
    t = (4, -1)
    M = frozenset((i, i) for i in range(4))
    K[(t, t, M)] = padd(K[(t, t, M)], [-1000 * cert.D])
    bl = build_blocks(K, TYPES["Ak"], 1)
    rej = [name(mu) for mu in SHAPES if certify_pd(bl[mu][1], Fr(0), Fr(1, n0), 1) is None]
    check(f"{s}: control: tampered diagonal entry destroys positivity", bool(rej), blocks=rej)


cert_blocks_all = {}


# ------------------------------------------------------------------ Audit 3: witnesses
def psd_exact(M):
    """LDL^T over Q with symmetric pivoting on zero pivots; returns (is PSD, pivots)"""
    A = [[Fr(z) for z in row] for row in M]
    n = len(A)
    if any(A[i][j] != A[j][i] for i in range(n) for j in range(i)):
        return False, []
    piv = []
    for k in range(n):
        p = A[k][k]
        piv.append(p)
        if p < 0 or (p == 0 and any(A[i][k] for i in range(k, n))):
            return False, piv
        if p == 0:
            continue
        nz = [i for i in range(k + 1, n) if A[i][k]]
        for i in nz:
            c = A[i][k] / p
            for j in nz:
                A[i][j] -= c * A[k][j]
        for i in nz:
            A[i][k] = Fr(0)
    return True, piv


def family(n, beta, kappa, e, pairs):
    """A_i on Q^n (+ Q^(n choose 2)), z_i = e_i - 1/n, Pi = projection onto the part of the pair
    space orthogonal to all stars, built here from its three entries"""
    prs = list(itertools.combinations(range(n), 2)) if pairs else []
    d = n + len(prs)
    same, adj, dis = Fr(n - 3, n - 1), -Fr(n - 3, (n - 1) * (n - 2)), Fr(2, (n - 1) * (n - 2))
    Pi = [[(same, adj, dis)[2 - len(set(p) & set(q))] for q in prs] for p in prs]
    idx = {p: a for a, p in enumerate(prs)}
    out = []
    for i in range(n):
        z = [Fr(int(a == i)) - Fr(1, n) for a in range(n)]
        A = [[Fr(0)] * d for _ in range(d)]
        for a in range(d):
            A[a][a] = Fr(1)
        for a in range(n):
            for b in range(n):
                A[a][b] += -beta * (int(a == b) - Fr(1, n)) + beta * n * z[a] * z[b] + kappa * (z[a] + z[b])
        if pairs:
            for l in range(n):
                if l != i:
                    col = idx[(min(i, l), max(i, l))]
                    for q in range(len(prs)):
                        A[n + q][l] += e * Pi[q][col]
                        A[l][n + q] += e * Pi[q][col]
        out.append(A)
    return out, Pi, prs


def int_scale(As):
    q = math.lcm(*[z.denominator for A in As for r in A for z in r])
    return q, [np.array([[int(z * q) for z in r] for r in A], dtype=object) for A in As]


def dp_vector(Ai, q, v, m, n):
    """m!-normalised average over distinct words applied to v, exact, by subset DP"""
    f = {0: np.array(v, dtype=object)}
    for _ in range(m):
        g = {}
        for S, w in f.items():
            for i in range(n):
                if not S >> i & 1:
                    T = S | 1 << i
                    y = Ai[i].dot(w)
                    g[T] = g[T] + y if T in g else y
        f = g
    tot = sum(f.values())
    den = q ** m * math.perm(n, m)
    return [Fr(int(z), den) for z in tot]


def dfs_vector(Ai, q, v, m, n):
    """the same sum, literally over all injective words"""
    tot = np.array(v, dtype=object) * 0

    def go(w, used, depth):
        nonlocal tot
        if depth == m:
            tot = tot + w
            return
        for i in range(n):
            if not used >> i & 1:
                go(Ai[i].dot(w), used | 1 << i, depth + 1)
    go(np.array(v, dtype=object), 0, 0)
    den = q ** m * math.perm(n, m)
    return [Fr(int(z), den) for z in tot]


def recurrence(n, m, beta, kappa, e):
    """average over orders of a used set T: c*1 + a*sum_{T} z_i + b*sum_{pairs in T} w_ij"""
    c, a, b = 1, 0, 0
    if isinstance(beta, Fr):
        c, a, b = Fr(1), Fr(0), Fr(0)
    for t in range(m):
        c1 = c - kappa * t * a / n
        a1 = (kappa * n * c - beta * t * a - e * b * t * (t - 1) / ((n - 1) * (n - 2))
              + t * ((1 - beta) * a - e * b * (t - 1) / (n - 2))) / (t + 1)
        b1 = (2 * e * a + (t - 1) * b) / (t + 1)
        c, a, b = c1, a1, b1
    return c


def audit_witnesses():
    data = json.load(open(os.path.join(WS, "m8_rational_witnesses.json")))
    v18 = json.load(open(os.path.join(WS, "step18_verdict.json")))["mission2_m8"]["witnesses"]
    items = [("lower", w, Fr(w["value"])) for w in data["lower"]] + [("upper", w, Fr(w["value"])) for w in data["upper"]]
    for n in (9, 10):
        w = json.load(open(os.path.join(WS, f"s16_m8_n{n}_upper_rational.json")))
        items.append((f"upper(s16 file)", w, Fr(w["lambda_"])))
    check("witness list covers lower n=8..13 and upper n=8,9,10",
          [w["n"] for w in data["lower"]] == list(range(8, 14)) and [w["n"] for w in data["upper"]] == [8, 9, 10])
    for side, w, claimed in items:
        n, beta, kappa, e = w["n"], Fr(w["beta"]), Fr(w["kappa"]), Fr(w["e"])
        pairs = e != 0
        As, Pi, prs = family(n, beta, kappa, e, pairs)
        d = len(As[0])
        ok = True
        if pairs:       # Pi is the projection that kills every star
            P = np.array(Pi, dtype=object)
            ok &= (P.dot(P) == P).all() and all(sum(P[a, b] for b, p in enumerate(prs) if i in p) == 0
                                                for i in range(n) for a in range(len(prs)))
        psd = [psd_exact(A) for A in As]
        ok &= all(z[0] for z in psd)
        ok &= all(sum(A[a][b] for A in As) == (n if a == b else 0) for a in range(d) for b in range(d))
        q, Ai = int_scale(As)
        one = [1] * n + [0] * (d - n)
        y = dp_vector(Ai, q, one, 8, n)
        c = y[0]
        ok &= y == [c * z for z in one]
        ok &= c == claimed and c == recurrence(n, 8, beta, kappa, e)
        ok &= c < -1 if side == "lower" else c > 1
        if side in v18:
            r = v18[side][str(n)]
            ok &= r["d"] == d and abs(r["lambda"] - float(c)) < 1e-12
        info = {}
        if n == 8:
            ok &= dfs_vector(Ai, q, one, 8, 8) == y
            info["direct_products"] = math.factorial(8)
        check(f"witness {side} (8,{n}): PSD, sum = nI, W1 = c1, |c| > 1", ok, d=d, c=str(c), value=round(float(c), 9),
              min_pivot=str(min(min(z[1]) for z in psd)), **info)
        if n == 8 and side == "lower":      # the full matrix W, not only one eigenvector
            cols = [dp_vector(Ai, q, [int(a == b) for a in range(d)], 8, n) for b in range(d)]
            tr = sum(cols[a][a] for a in range(d))
            check("witness lower (8,8): full matrix W symmetric and commutes with permutations",
                  all(cols[a][b] == cols[b][a] and cols[a][b] == cols[1][0] for a in range(d) for b in range(d) if a != b)
                  and len({cols[a][a] for a in range(d)}) == 1, trace=float(tr))
    # spin-1 octahedron, 3 x 3 Gaussian integers, padded by two identities
    vs = [(0, 1, s * 1j) for s in (1, -1)] + [(s * 1j, 0, 1) for s in (1, -1)] + [(1, s * 1j, 0) for s in (1, -1)]
    mats = [[[Fr(3, 2) * int((complex(a) * complex(b).conjugate()).real) for b in v] for a in v] for v in vs]
    imag = [[[Fr(3, 2) * int((complex(a) * complex(b).conjugate()).imag) for b in v] for a in v] for v in vs]
    real6 = []                              # real embedding [[Re,-Im],[Im,Re]]
    for R, S in zip(mats, imag):
        real6.append([R[a] + [-z for z in S[a]] for a in range(3)] + [S[a] + R[a] for a in range(3)])
    eye = [[Fr(int(a == b)) for b in range(6)] for a in range(6)]
    for m, As in ((6, real6), (8, real6 + [eye, eye])):
        q, Ai = int_scale(As)
        cols = [dp_vector(Ai, q, [int(a == b) for a in range(6)], m, m) for b in range(6)]
        ok = all(psd_exact(A)[0] for A in As)
        ok &= all(sum(A[a][b] for A in As) == (m if a == b else 0) for a in range(6) for b in range(6))
        ok &= all(cols[b][a] == (Fr(81, 80) if a == b else 0) for a in range(6) for b in range(6))
        ok &= dfs_vector(Ai, q, [1, 0, 0, 0, 0, 0], m, m) == cols[0]
        check(f"spin-1 octahedron{' + 2 identities' if m == 8 else ''}: W_({m},{m}) = 81/80 I exactly", ok)


def probe_true_side(side):
    """try to break the positive side with the same three-parameter family (floating point)"""
    for n0 in [14 if side == "L" else 11]:
        worst = {}
        for n in range(n0, n0 + 8):
            b = np.linspace(-1 / (n - 2), 1, 400)[:, None, None]
            k = np.linspace(0, 1, 101)[None, :, None] * np.sqrt((1 + b * (n - 2)) / (n - 1))
            e = np.linspace(0, 1, 41)[None, None, :] * np.sqrt(np.maximum(1 - b, 0) * (n - 2) / (n - 3))
            c = recurrence(n, 8, b, k, e)
            worst[n] = float(c.min() if side == "L" else c[c < 1 - 1e-9].max())
            viol = (c.min() < -1) if side == "L" else (c.max() > 1 + 1e-9)
            if viol:
                break
        check(f"{side}: no violation found in the three-parameter family for n = {n0}..{n0+7}", not viol,
              extreme={a: round(z, 6) for a, z in worst.items()})


def audit_headers(certs):
    check("certificate headers", all(c.raw["m"] == 8 and c.e == [0] + [1] * 7 for c in certs.values())
          and certs["L"].n0 == 14 and certs["U"].n0 == 11)


# independent jobs; EXPECTED = number of checks each must report, so that nothing can be skipped silently
JOBS = [("headers", None)] + [("identity", s) for s in "LU"] + [("dp", None)]
JOBS += [("matrix", i) for i in range(len(MATRIX_JOBS))] + [("isotypic", None)]
JOBS += [("spectral", i) for i in range(len(SPECTRAL_JOBS))] + [("positivity", s) for s in "LU"]
JOBS += [("witnesses", None)] + [("probe", s) for s in "LU"]
EXPECTED = {"headers": 1, "identity": 7, "dp": 2, "matrix": 1, "isotypic": 9, "spectral": 1,
            "positivity": 29, "witnesses": 15, "probe": 1}


def run_job(job):
    kind, arg = job
    RESULTS.clear()
    certs = {s: Cert(s) for s in "LU"} if kind in ("headers", "identity", "matrix", "spectral", "positivity") else None
    {"headers": lambda: audit_headers(certs), "identity": lambda: audit_identity(certs[arg]), "dp": audit_dp,
     "matrix": lambda: audit_matrix_job(certs, arg), "isotypic": audit_isotypic,
     "spectral": lambda: spectral_selftest(certs, arg), "positivity": lambda: audit_positivity(certs[arg]),
     "witnesses": audit_witnesses, "probe": lambda: probe_true_side(arg)}[kind]()
    return list(RESULTS)


def main():
    workers = max(1, min(8, (os.cpu_count() or 2) // 2))
    results, bad = [], []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        futures = [(job, pool.submit(run_job, job)) for job in JOBS]
        for job, fu in futures:
            try:
                got = fu.result(timeout=600)
            except Exception as ex:             # a crash or timeout is a failure, never a skip
                bad.append(f"{job}: {type(ex).__name__}: {ex}")
                continue
            want = EXPECTED[job[0]] + (job == ("positivity", "U"))
            if len(got) != want:
                bad.append(f"{job}: {len(got)} checks reported, {want} expected")
            results += got
    bad += [r["name"] for r in results if not r["ok"]]
    print(f"{sum(r['ok'] for r in results)}/{len(results)} checks passed in {time.time()-T0:.0f}s", flush=True)
    for b in bad:
        print("FAILED:", b)
    if "--json" in sys.argv:
        out = sys.argv[sys.argv.index("--json") + 1]
        with open(out, "w") as fh:
            json.dump(dict(passed=not bad, checks=len(results), failed=bad, seconds=round(time.time() - T0, 1),
                           results=results), fh, indent=1, default=str)
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
