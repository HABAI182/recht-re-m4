"""Hostile referee, round 1: independent audit of the m = 6 uniform certificates and of the
rational counterexamples.  Shares no code with the generator or with the earlier verifiers.

Usage:  python src/m6_referee_r1_verify.py [--json OUT]     (exit code 0 only if every check passes)

Conventions, re-derived here:
  X_i >= 0, sum X_i <= I, X_0 = I - sum X_i, W = n^6/(n)_6 * sum_{distinct} X_i1...X_i6
  claim:  I + s W = sum_{u,v} K0(u,v) u^* X_0 v + sum_k sum_{u,v} K1_k(u,v) u^* X_k v
  u, v run over ALL words of length <= 3 in 1..n;  u^* is u reversed;  s = +1 (L), -1 (U).
  K0 is S_n-invariant, K1_k is invariant under the stabiliser of k and K1_{pi k}(pi u, pi v) = K1_k(u, v).
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import itertools
import json
import math
import sys
import time
from collections import Counter
from fractions import Fraction as Fr

import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WS = os.path.join(ROOT, "workspace")
T0 = time.time()
RESULTS = {}      # check name -> {"pass": bool, ...}
OBS = {}          # recorded facts that are not pass/fail


def record(name, ok, **info):
    RESULTS[name] = {"pass": bool(ok), **info}
    text = ", ".join(f"{k}={v}" for k, v in info.items())
    print(f"[{'PASS' if ok else 'FAIL'}] {time.time()-T0:6.1f}s {name}: {text[:420]}", flush=True)


# ------------------------------------------------------------------ polynomials (low degree first)
def padd(a, b, c=1):
    r = [0] * max(len(a), len(b))
    for i, v in enumerate(a):
        r[i] += v
    for i, v in enumerate(b):
        r[i] += c * v
    return r


def pmul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, v in enumerate(a):
        if v:
            for j, w in enumerate(b):
                r[i + j] += v * w
    return r


def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def pval(a, x):
    r = 0
    for c in reversed(a):
        r = r * x + c
    return r


DEN = [1]
for _j in range(1, 6):
    DEN = pmul(DEN, [1, -_j])          # D(x) = prod_{j=1..5} (1 - j x) = (n)_6 / n^6


# ------------------------------------------------------------------ orbits of word pairs
def canon(u, v):
    """Orbit label of (u, v): letters renamed by first appearance; the marked letter 'k' stays."""
    m = {"k": "k"}
    out = []
    for w in (u, v):
        r = []
        for c in w:
            if c not in m:
                m[c] = len(m) - 1
            r.append(m[c])
        out.append(tuple(r))
    return out[0], out[1]


def patterns(maxlen, marked):
    """All word patterns of length <= maxlen, optionally with the marked letter."""
    res = []

    def go(w, b):
        res.append(tuple(w))
        if len(w) < maxlen:
            for c in (["k"] if marked else []) + list(range(b + 1)):
                go(w + [c], b + (c == b))
    go([], 0)
    return sorted(res, key=lambda w: (len(w), [str(c) for c in w]))


def nletters(p):
    return len({c for c in p if c != "k"})


def matchings(a, b):
    """Partial injections range(a) -> range(b), as dicts from b-letters to a-letters."""
    for r in range(min(a, b) + 1):
        for A in itertools.combinations(range(a), r):
            for B in itertools.permutations(range(b), r):
                yield dict(zip(B, A))


def all_orbits(marked):
    pats = patterns(3, marked)
    res = set()
    for p in pats:
        for q in pats:
            bp = nletters(p)
            for M in matchings(bp, nletters(q)):
                f = {**{c: ("q", c) for c in range(nletters(q))}, **M, "k": "k"}
                res.add(canon(p, tuple(f[c] for c in q)))
    return res


def load(side):
    raw = json.load(open(os.path.join(WS, f"m6_uniform_cert_{side}.json")))
    if raw["e"] != [0, 1, 1, 1, 1, 1] or raw["m"] != 6 or raw["side"] != side:
        raise ValueError("unexpected header")
    fr = [[Fr(c) for c in e["num"]] for e in raw["kernel"]]
    scale = math.lcm(*[c.denominator for r in fr for c in r])
    K = {"A0": {}, "Ak": {}}
    clash = dup = 0
    for e, r in zip(raw["kernel"], fr):
        num = trim([int(c * scale) for c in r])
        for key in {canon(e["u"], e["v"]), canon(e["v"], e["u"])}:
            if key in K[e["X"]]:
                dup += 1
                clash += K[e["X"]][key] != num
            K[e["X"]][key] = num
    return {"side": side, "sign": 1 if side == "L" else -1, "n0": raw["n0"], "scale": scale,
            "K": K, "raw": raw, "dup": dup, "clash": clash}


# ------------------------------------------------------------------ Audit 1.3: identity for all n
def identity_residual(cert):
    """Number of word patterns (length <= 7) with a nonzero residual, as polynomials in x times D(x)."""
    K0, K1 = cert["K"]["A0"], cert["K"]["Ak"]
    bad, total = [], 0
    for w in patterns(7, False):
        total += 1
        L, r = len(w), []
        for i in range(max(0, L - 3), min(3, L) + 1):                   # w = u^* v
            r = padd(r, K0[canon(w[:i][::-1], w[i:])])
        for i in range(max(0, L - 4), min(3, L - 1) + 1):               # w = u^* k v
            u, v, k = w[:i][::-1], w[i + 1:], w[i]
            r = padd(r, K0[canon(u, v)], -1)                            # X_0 = 1 - sum X_k
            mk = lambda z: tuple("k" if c == k else c for c in z)
            r = padd(r, K1[canon(mk(u), mk(v))])
        if L == 0:
            r = padd(r, DEN, -cert["scale"])
        if w == (0, 1, 2, 3, 4, 5):                                     # n^6/(n)_6 = 1/D
            r = padd(r, [1], -cert["scale"] * cert["sign"])
        if trim(r):
            bad.append(w)
    return bad, total


# ------------------------------------------------------------------ full (unreduced) kernels
class Full:
    """Orbit-index matrices on all words of length <= 3 over 1..n (letter 0 is the marked one)."""

    def __init__(self, n):
        self.n = n
        self.words = [w for L in range(4) for w in itertools.product(range(n), repeat=L)]
        self.pos = {w: i for i, w in enumerate(self.words)}
        self.labels, self.idx = {}, {}
        for X in ("A0", "Ak"):
            ws = self.words if X == "A0" else [tuple("k" if c == 0 else c for c in w) for w in self.words]
            lab, W = {}, len(ws)
            idx = np.empty((W, W), dtype=np.int64)
            for i, u in enumerate(ws):
                m0, ru = {"k": "k"}, []
                for c in u:
                    if c not in m0:
                        m0[c] = len(m0) - 1
                    ru.append(m0[c])
                ru, cache = tuple(ru), {}
                for j, v in enumerate(ws):
                    sig = tuple(m0.get(c, (c,)) for c in v)
                    key = cache.get(sig)
                    if key is None:
                        m, rv = dict(m0), []
                        for c in v:
                            if c not in m:
                                m[c] = len(m) - 1
                            rv.append(m[c])
                        key = cache[sig] = lab.setdefault((ru, tuple(rv)), len(lab))
                    idx[i, j] = key
            self.labels[X], self.idx[X] = list(lab), idx

    def exact(self, cert, X):
        """Integer matrix; true kernel = matrix / common(cert)."""
        n, dg = self.n, 14
        vals = np.empty(len(self.labels[X]), dtype=object)
        for i, key in enumerate(self.labels[X]):
            p = cert["K"][X][key]
            vals[i] = sum(c * n ** (dg - r) for r, c in enumerate(p))
        return vals[self.idx[X]]

    def common(self, cert):
        n, dg = self.n, 14
        return cert["scale"] * sum(c * n ** (dg - r) for r, c in enumerate(DEN))

    def numeric(self, cert, X):
        c = self.common(cert)
        vals = np.array([float(Fr(int(sum(a * self.n ** (14 - r) for r, a in enumerate(cert["K"][X][key]))), c))
                         for key in self.labels[X]])
        return vals[self.idx[X]]

    def swap(self, k):
        f = lambda c: k if c == 0 else 0 if c == k else c
        return np.array([self.pos[tuple(f(c) for c in w)] for w in self.words])


def word_values(full, A, one):
    vals = [one]
    for w in full.words[1:]:
        vals.append(vals[full.pos[w[:-1]]].dot(A[w[-1]]))
    return vals


def brute_W(A, one, m=6):
    """sum over injective m-tuples, straight from the definition (tuple by tuple)."""
    n, tot, count = len(A), one * 0, 0

    def go(P, used, depth):
        nonlocal tot, count
        if depth == m:
            tot = tot + P
            count += 1
            return
        for i in range(n):
            if i not in used:
                go(P.dot(A[i]), used | {i}, depth + 1)
    go(one, frozenset(), 0)
    if count != math.perm(n, m):
        raise ValueError("tuple count")
    return tot


def float_identity(full, cert, K0, K1, d, slack, rng):
    n = full.n
    G = [rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)) for _ in range(n)]
    A = [g @ g.conj().T * rng.uniform(0.2, 2) for g in G]
    S = sum(A)
    if slack:
        A = [a * rng.uniform(0.5, 0.95) / np.linalg.eigvalsh(S)[-1] for a in A]
    else:
        e, Q = np.linalg.eigh(S)
        R = Q @ np.diag(e ** -0.5) @ Q.conj().T
        A = [R @ a @ R for a in A]
    I = np.eye(d, dtype=complex)
    A0 = I - sum(A)
    V = np.array(word_values(full, A, I))                       # word -> matrix;  u^* = V[u]^H
    rhs = np.einsum("uba,bc,ucd->ad", V.conj(), A0, np.einsum("uv,vcd->ucd", K0, V))
    for k in range(n):
        p = full.swap(k)
        rhs = rhs + np.einsum("uba,bc,ucd->ad", V.conj(), A[k], np.einsum("uv,vcd->ucd", K1[np.ix_(p, p)], V))
    W = brute_W(A, I) * n ** 6 / math.perm(n, 6)
    return float(np.abs(I + cert["sign"] * W - rhs).max()), float(np.linalg.eigvalsh(A0)[0])


def exact_identity(full, cert, slack, rng):
    """Same identity with integer arithmetic, d = 2 complex matrices written as 4 x 4 real ones."""
    n, d = full.n, 2
    mats = []
    for _ in range(n):
        re, im = rng.integers(-2, 3, size=(d, d)), rng.integers(-2, 3, size=(d, d))
        g = np.block([[re, -im], [im, re]]).astype(object)
        mats.append(g.dot(g.T))
    I = np.eye(2 * d, dtype=int).astype(object)
    q = int(sum(int(np.trace(m)) for m in mats)) + 1               # sum <= (q-1) I
    if not slack:
        mats[-1] = q * I - sum(mats[:-1])                          # then X_0 = 0 and X_n > 0
    A0 = q * I - sum(mats)
    if psd_pivots(A0.tolist())[0] is False or psd_pivots(mats[-1].tolist())[0] is False:
        raise ValueError("not PSD")
    V = np.array([v * q ** (3 - len(w)) for v, w in zip(word_values(full, mats, I), full.words)], dtype=object)
    Vc = V[:, :, :d]                                               # first complex column block suffices
    N = len(full.words)
    flat = Vc.reshape(N, -1)
    rhs = 0
    for k in range(-1, n):
        if k < 0:
            K, X, p = full.exact(cert, "A0"), A0, None
            KV = K.dot(flat)
        else:
            if k == 0:
                K1 = full.exact(cert, "Ak")
            X, p = mats[k], full.swap(k)
            KV = K1.dot(flat[p])[p]                                # swap is an involution
        KV = KV.reshape(N, 2 * d, d)
        XV = np.einsum("bc,uca->uba", X, V)                        # X V[u]; its transpose is V[u]^* X
        rhs = rhs + np.einsum("uba,ubc->ac", XV, KV)
    # rhs / (q^7 common) = I + s n^6/(n)_6 * brute / q^6
    com, W = full.common(cert), brute_W(mats, I)[:, :d]
    diff = rhs * math.perm(n, 6) - com * (I[:, :d] * q ** 7 * math.perm(n, 6) + cert["sign"] * n ** 6 * q * W)
    return all(int(z) == 0 for z in diff.ravel())


def rank_mod(M, p=2147483629):
    A = np.array([[int(z) % p for z in r] for r in M.tolist()], dtype=np.int64)
    r, N = 0, len(A)
    for c in range(N):
        piv = np.nonzero(A[r:, c])[0]
        if len(piv) == 0:
            continue
        i = r + piv[0]
        A[[r, i]] = A[[i, r]]
        A[r] = A[r] * pow(int(A[r, c]), -1, p) % p
        f = A[r + 1:, c].copy()
        nz = np.nonzero(f)[0]
        A[r + 1 + nz] = (A[r + 1 + nz] - (f[nz, None] * A[r][None, :]) % p) % p
        r += 1
        if r == N:
            break
    return r


# ------------------------------------------------------------------ exact definiteness
def psd_pivots(M):
    """Exact LDL^T over Q.  Returns (is_psd, pivots); a zero pivot is allowed only with a zero column."""
    n = len(M)
    A = [[Fr(M[i][j]) for j in range(n)] for i in range(n)]
    piv = []
    for i in range(n):
        d = A[i][i]
        piv.append(d)
        if d < 0 or (d == 0 and any(A[j][i] != 0 for j in range(i + 1, n))):
            return False, piv
        if d == 0:
            continue
        for j in range(i + 1, n):
            if A[j][i]:
                f = A[j][i] / d
                for l in range(i + 1, j + 1):
                    if A[l][i]:
                        A[j][l] -= f * A[l][i]
    return True, piv


def bernstein(P, lo, hi):
    """Integer matrices C_r with (1+t)^deg M((lo + hi t)/(1+t)) * (positive constant) = sum C_r t^r."""
    m = len(P)
    deg = max((len(P[i][j]) - 1 for i in range(m) for j in range(m)), default=0)
    Q = math.lcm(lo.denominator, hi.denominator)
    a, b = int(lo * Q), int(hi * Q)
    pw = []
    for k in range(deg + 1):
        r = [Q ** (deg - k)]
        for _ in range(k):
            r = pmul(r, [a, b])
        for _ in range(deg - k):
            r = pmul(r, [1, 1])
        pw.append(r)
    C = [[[0] * m for _ in range(m)] for _ in range(deg + 1)]
    for i in range(m):
        for j in range(m):
            for k, c in enumerate(P[i][j]):
                if c:
                    for r in range(deg + 1):
                        C[r][i][j] += c * pw[k][r]
    return deg, C


def interval_pd(P, lo, hi):
    deg, C = bernstein(P, lo, hi)
    mn = None
    for r in [0, deg] + list(range(1, deg)):
        ok, piv = psd_pivots(C[r])
        if not ok or min(piv) <= 0:
            return False, None
        mn = min(piv) if mn is None else min(mn, min(piv))
    return True, mn


def cover(P, hi, maxdepth=7):
    """Closed subintervals of [0, hi] on which all coefficient matrices are PD; None if bisection fails."""
    out, stack = [], [(Fr(0), hi, 0)]
    while stack:
        a, b, dep = stack.pop()
        ok, _ = interval_pd(P, a, b)
        if ok:
            out.append((a, b))
        elif dep == maxdepth:
            return None
        else:
            c = (a + b) / 2
            stack += [(c, b, dep + 1), (a, c, dep + 1)]
    return out


def covers(iv, hi):
    return bool(iv) and iv[0][0] == 0 and iv[-1][1] == hi and all(iv[i + 1][0] <= iv[i][1] for i in range(len(iv) - 1)) \
        and all(a < b for a, b in iv)


# ------------------------------------------------------------------ representation theory
# Words of a fixed pattern with b free letters = injections [b] -> [N]  (N = n for K0, n-1 for K1).
# Harmonic functions w on injective j-tuples (every one-coordinate marginal vanishes) form
# sum over mu |- j of S^{(N-j, mu)} (x) S^mu.  For an injection iota:[j] -> [b] the map
# T_iota w (phi) = w(phi o iota) is S_N-equivariant.  On one irreducible copy, <T_a w, K T_b w> is a
# scalar matrix entry (Schur), so K >= 0 iff all blocks B_mu >= 0 once the T_a are a full independent set.
MU = {"0": 0, "1": 1, "2": 2, "11": 2, "3": 3, "21": 3, "111": 3}


def perm_sign(s):
    return (-1) ** sum(s[i] > s[j] for i in range(len(s)) for j in range(i + 1, len(s)))


def test_function(mu):
    """Integer function on injective j-tuples of points 0..2j-1, in one irreducible copy, as a dict."""
    j = MU[mu]
    w0 = {tuple(2 * i + e for i, e in enumerate(E)): (-1) ** sum(E) for E in itertools.product((0, 1), repeat=j)}
    perms = list(itertools.permutations(range(j)))
    if mu == "21":            # (1 + (01)) (1 - (02)), a Young symmetrizer
        def gmul(s, t):
            return tuple(s[t[i]] for i in range(3))
        c = Counter()
        for s, a in (((0, 1, 2), 1), ((1, 0, 2), 1)):
            for t, b in (((0, 1, 2), 1), ((2, 1, 0), -1)):
                c[gmul(s, t)] += a * b
    else:
        c = {s: (perm_sign(s) if set(mu) == {"1"} else 1) for s in perms}
    w = Counter()
    for t, a in w0.items():
        for s, b in c.items():
            w[tuple(t[s[i]] for i in range(j))] += a * b
    return {t: a for t, a in w.items() if a}


def is_harmonic(w, j):
    for i in range(j):
        s = Counter()
        for t, a in w.items():
            s[t[:i] + t[i + 1:]] += a
        if any(s.values()):
            return False
    return True


def embeddings(mu, b):
    j = MU[mu]
    if mu == "21":
        return [(0, 1, 2), (1, 2, 0)] if b == 3 else []
    return list(itertools.combinations(range(b), j))


def basis(mu, marked):
    return [(p, i) for p in patterns(3, marked) for i in embeddings(mu, nletters(p))]


def moment(w, sa, sb):
    """sum over injective placements of the slots in sa, sb of w(slots sa) w(slots sb)."""
    tot = 0
    for s, a in w.items():
        for t, b in w.items():
            f, g, ok = {}, {}, True
            for sl, pt in list(zip(sa, s)) + list(zip(sb, t)):
                if f.setdefault(sl, pt) != pt or g.setdefault(pt, sl) != sl:
                    ok = False
                    break
            if ok:
                tot += a * b
    return tot


def block(mu, X, kernel):
    """Polynomial matrix P(x), x = 1/n:  P_ab = x^{e_a+e_b} D(x) <T_a w, K T_b w>, e = b_p - j.
    kernel(u, v) returns the numerator polynomial over D (or None to skip)."""
    marked = X == "Ak"
    delta = 1 if marked else 0
    j, w, B = MU[mu], test_function(mu), basis(mu, marked)
    P = [[[] for _ in B] for _ in B]
    memo = {}
    for a, (p, ia) in enumerate(B):
        bp = nletters(p)
        for b, (q, ib) in enumerate(B):
            if b < a:
                continue
            bq, acc = nletters(q), []
            for M in matchings(bp, bq):
                f = {**{c: bp + c for c in range(bq)}, **M, "k": "k"}
                num = kernel(p, tuple(f[c] for c in q), len(M) == bp == bq)
                if not num:
                    continue
                sa, sb = ia, tuple(f[c] for c in ib)
                key = (sa, sb)
                if key not in memo:
                    memo[key] = moment(w, sa, sb)
                if memo[key] == 0:
                    continue
                s = len(set(sa) | set(sb))
                free = bp + bq - len(M) - s
                ex = (bp - j) + (bq - j) - free
                if ex < 0:
                    raise ValueError("scaling exponent")
                t = [0] * ex + [memo[key]]                          # x^free (N-s)(N-s-1)... , N = 1/x - delta
                for i in range(free):
                    t = pmul(t, [1, -(delta + s + i)])
                acc = padd(acc, pmul(t, num))
            P[a][b] = trim(acc)
            P[b][a] = P[a][b]
    return B, P


def irrep_dim(mu, N):
    lam = [N - MU[mu]] + ([int(c) for c in mu] if mu != "0" else [])
    if any(lam[i] < lam[i + 1] for i in range(len(lam) - 1)):
        return None
    conj = [sum(r > c for r in lam) for c in range(lam[0])]
    h = 1
    for r, L in enumerate(lam):
        for c in range(L):
            h *= L - c + conj[c] - r - 1
    return math.factorial(N) // h


def cert_kernel(cert, X):
    K = cert["K"][X]
    return lambda u, v, same: K[canon(u, v)]


def gram_kernel(u, v, same):
    """Identity kernel: 1 iff the two words are equal."""
    return [1] if tuple(u) == tuple(v) else None


# ------------------------------------------------------------------ Audit 1 and 2 drivers
def audit_identity(certs, fulls):
    rng = np.random.default_rng(20261221)
    for s, c in certs.items():
        for X, mk in (("A0", False), ("Ak", True)):
            want = all_orbits(mk)
            ok = set(c["K"][X]) == want and c["clash"] == 0
            record(f"A1.schema.{s}.{X}", ok, orbits=len(want), clashes=c["clash"])
        bad, tot = identity_residual(c)
        record(f"A1.symbolic_identity.{s}", not bad and tot == 1156, patterns=tot, nonzero=len(bad))
    for s, ns in (("L", (8, 9)), ("U", (7, 8, 9))):
        for n in ns:
            full, c = fulls[n], certs[s]
            K0, K1 = full.numeric(c, "A0"), full.numeric(c, "Ak")
            errs, a0 = [], []
            for d in (2, 3):
                for slack in (False, True):
                    e, m0 = float_identity(full, c, K0, K1, d, slack, rng)
                    errs.append(e)
                    a0.append(m0)
            record(f"A1.concrete_float.{s}.n{n}", max(errs) < 1e-12, max_abs_err=max(errs),
                   d="2,3", A0_min_eig=[float(f"{z:.2e}") for z in a0])
            wrong = dict(c, sign=-c["sign"])
            e, _ = float_identity(full, wrong, K0, K1, 2, False, rng)
            RESULTS[f"A1.concrete_float.{s}.n{n}"]["wrong_sign_error"] = e
            if n == c["n0"]:
                ok = all(exact_identity(full, c, sl, rng) for sl in (False, True))
                record(f"A1.concrete_exact.{s}.n{n}", ok, d=2, arithmetic="integers", X0="0 and >0")


def spectrum_from_blocks(c, X, n, blocks):
    N, out = n - (X == "Ak"), []
    D = float(pval(DEN, Fr(1, n)) * c["scale"])
    x = Fr(1, n)
    for mu, (B, P) in blocks[X].items():
        e = [nletters(p) - MU[mu] for p, _ in B]
        ev = lambda Q, dd: np.array([[float(pval(Q[a][b], x) * n ** (e[a] + e[b])) / dd for b in range(len(B))]
                                     for a in range(len(B))])
        G = ev(GRAMS[X][mu][1], 1.0)
        Li = np.linalg.inv(np.linalg.cholesky(G))
        lam = np.linalg.eigvalsh(Li @ ev(P, D) @ Li.T)
        out += list(np.repeat(lam, irrep_dim(mu, N)))
    return np.sort(out)


GRAMS = {}


def audit_reps():
    for mu, j in MU.items():
        w = test_function(mu)
        if not w or not is_harmonic(w, j):
            record("A2.harmonic", False, mu=mu)
            return
    record("A2.harmonic_test_functions", True, count=7)
    for X, mk in (("A0", False), ("Ak", True)):
        GRAMS[X] = {mu: block(mu, X, gram_kernel) for mu in MU}
        reduced = {}
        for mu, (B, P) in GRAMS[X].items():
            # <T_a w, T_b w> is 0 for different patterns and O(N^{b-j}) for equal ones, so the scaling
            # x^{2(b-j)} of block() leaves a factor x^{b-j} in each pattern block; divide it out exactly.
            e = [nletters(p) - MU[mu] for p, _ in B]
            if any(any(P[a][b][:e[a]]) or (P[a][b] and B[a][0] != B[b][0]) for a in range(len(B)) for b in range(len(B))):
                raise ValueError("Gram structure")
            reduced[mu] = [[P[a][b][e[a]:] for b in range(len(B))] for a in range(len(B))]
        cnt = Counter(nletters(p) for p in patterns(3, mk))
        want = {mu: sum(c * math.comb(b, j) * {"21": 2}.get(mu, 1) for b, c in cnt.items() if b >= j)
                for mu, j in MU.items()}
        size = {mu: len(GRAMS[X][mu][0]) for mu in MU}
        # dimension count: both sides are polynomials in N of degree <= 3, checked at 60 values of N
        dims = all(sum(size[mu] * irrep_dim(mu, N) for mu in MU) == sum((N + mk) ** L for L in range(4))
                   for N in range(6, 66))
        # Gram matrices of the embeddings must be PD for every N >= 6
        hi = Fr(1, 7) if mk else Fr(1, 6)
        gr = {mu: covers(cover(reduced[mu], hi), hi) for mu in MU}
        record(f"A2.isotypic_complete.{X}", size == want and dims and all(gr.values()), sizes=list(size.values()),
               dim_sum_ok=dims, gram_PD_all_N_ge_6=all(gr.values()))
    # below the range two shapes disappear
    OBS["invalid_shapes_N5"] = [mu for mu in MU if irrep_dim(mu, 5) is None]
    ok6 = all(irrep_dim(mu, 6) for mu in MU)
    record("A2.shapes_valid_from_N6", ok6 and OBS["invalid_shapes_N5"] == ["3"], dims_N6=[irrep_dim(mu, 6) for mu in MU],
           invalid_at_N5=OBS["invalid_shapes_N5"])


def audit_blocks(c):
    s, n0 = c["side"], c["n0"]
    hi, blocks, table = Fr(1, n0), {}, {}
    for X in ("A0", "Ak"):
        blocks[X] = {mu: block(mu, X, cert_kernel(c, X)) for mu in MU}
        for mu, (B, P) in blocks[X].items():
            name, Q, extra = f"{X}_{mu}", P, {}
            if s == "U" and name == "Ak_0":
                # y_w = n^{-|w|}: in the scaled basis v_p = x^{|p|-b_p}; v = 1 at the empty word
                v = [[0] * (len(p) - nletters(p)) + [1] for p, _ in B]
                res = 0
                for row in P:
                    acc = []
                    for e, vv in zip(row, v):
                        acc = padd(acc, pmul(e, vv))
                    res += bool(trim(acc))
                i0 = [p for p, _ in B].index(())
                keep = [i for i in range(len(B)) if i != i0]
                Q = [[P[i][j] for j in keep] for i in keep]
                extra = {"full_size": len(B), "nonzero_rows_of_Mv": res, "v_at_removed_index": v[i0] == [1]}
            iv = cover(Q, hi)
            ok = covers(iv, hi) if iv else False
            deg = max(len(e) - 1 for r in Q for e in r)
            decl = c["raw"]["psd"][name]
            ok = ok and decl["size"] == len(Q) and extra.get("nonzero_rows_of_Mv", 0) == 0 and extra.get("v_at_removed_index", True)
            table[name] = {"size": len(Q), "deg": deg, "intervals": len(iv) if iv else None,
                           "declared_intervals": decl["subintervals"],
                           "endpoints": [str(a) for a, _ in iv] + [str(iv[-1][1])] if iv else None, **extra}
            record(f"A2.block.{s}.{name}", ok, **{k: v for k, v in table[name].items()})
    c["blocks"], c["table"] = blocks, table
    record(f"A2.denominator_positive.{s}", all(1 - j * hi > 0 for j in range(1, 6)), D_at_1_over_n0=str(pval(DEN, hi)))


def audit_full(certs, fulls):
    for s, ns in (("L", (8, 9)), ("U", (7, 8, 9))):
        c = certs[s]
        for n in ns:
            full = fulls[n]
            for X in ("A0", "Ak"):
                E = full.exact(c, X)
                sym = bool((E == E.T).all())
                ev = np.linalg.eigvalsh(full.numeric(c, X))
                pred = spectrum_from_blocks(c, X, n, c["blocks"])
                gap = float(np.abs(ev - pred).max() / abs(ev[-1]))
                info = dict(size=len(ev), symmetric=sym, min_eig=float(ev[0]), second=float(ev[1]), max_eig=float(ev[-1]),
                            spectrum_vs_blocks_rel=gap)
                ok = sym and len(pred) == len(ev) and gap < 1e-12
                if s == "U" and X == "Ak":
                    y = np.array([n ** (3 - len(w)) for w in full.words], dtype=object)
                    ker = all(int(z) == 0 for z in E.dot(y))
                    r = rank_mod(E)
                    # The zero eigenvalue is exact (E y = 0, rank >= rank mod p = size - 1).  Its computed value is
                    # rounding noise of size about eps*|K|, which can exceed 1e-12; so test K + t y y^T instead.
                    z = np.array([float(n) ** -len(w) for w in full.words])
                    z /= np.linalg.norm(z)
                    defl = float(np.linalg.eigvalsh(full.numeric(c, X) + 10 * np.outer(z, z))[0])
                    noise = 2.3e-16 * len(ev) * float(ev[-1])
                    info.update(exact_kernel_vector=ker, rank_mod_p=r, min_eig_after_deflation=defl,
                                raw_min_eig_ge_minus_1e_12=bool(ev[0] >= -1e-12), float_error_bound=noise)
                    ok = ok and ker and r == len(ev) - 1 and defl > noise and abs(ev[0]) < noise
                else:
                    ok = ok and ev[0] > 1e-9
                # exact counterpart at this n: rational LDL^T of all 7 blocks, nullity counted with multiplicity
                exact = [(mu, *psd_pivots([[pval(e, Fr(1, n)) for e in r] for r in P])) for mu, (B, P) in c["blocks"][X].items()]
                null = sum(piv.count(0) * irrep_dim(mu, n - (X == "Ak")) for mu, _, piv in exact)
                info.update(exact_blocks_psd=all(z[1] for z in exact), exact_nullity=null)
                ok = ok and info["exact_blocks_psd"] and null == int(s == "U" and X == "Ak")
                record(f"A1.full_kernel.{s}.n{n}.{X}", ok, **info)


def audit_controls(certs, fulls):
    """The verifier must reject false inputs."""
    c = certs["L"]
    K = {X: dict(c["K"][X]) for X in c["K"]}
    key = canon((0, 1), (2,))
    for z in {key, canon(key[1], key[0])}:
        K["A0"][z] = padd(K["A0"][z], [1])
    bad, _ = identity_residual(dict(c, K=K))
    record("NC.tampered_entry_rejected", bool(bad), change="one coefficient by 1/scale", patterns_hit=len(bad))
    record("NC.wrong_sign_rejected", bool(identity_residual(dict(c, sign=-1))[0]))
    # the lower certificate must fail at n = 7, since the inequality fails there
    neg = [(X, mu) for X in ("A0", "Ak") for mu, (B, P) in c["blocks"][X].items()
           if not psd_pivots([[pval(e, Fr(1, 7)) for e in r] for r in P])[0]]
    record("NC.L_kernel_not_PSD_at_n7", bool(neg), indefinite_blocks=[f"{a}_{b}" for a, b in neg])
    c = certs["U"]
    neg = [(X, mu) for X in ("A0", "Ak") for mu, (B, P) in c["blocks"][X].items()
           if not psd_pivots([[pval(e, Fr(1, 6)) for e in r] for r in P])[0]]
    record("NC.U_kernel_not_PSD_at_n6", bool(neg), indefinite_blocks=[f"{a}_{b}" for a, b in neg])


# ------------------------------------------------------------------ Audit 3
def obj(M):
    return np.array(M, dtype=object)


def subset_sum(A, m, palindromic=False):
    """Exact sum over injective m-tuples by a recursion over the SET of used indices.
    plain: A_i1...A_im.  palindromic: A_im...A_i1 A_i1...A_im."""
    n, d = len(A), len(A[0])
    level = {0: np.eye(d, dtype=int).astype(object)}
    for _ in range(m):
        new = {}
        for S, M in level.items():
            for i in range(n):
                if not S >> i & 1:
                    P = A[i].dot(M).dot(A[i]) if palindromic else M.dot(A[i])
                    T = S | 1 << i
                    new[T] = new[T] + P if T in new else P
        level = new
    return sum(level.values())


def scalar_of(M, vec=None):
    """If M v = c v return c (or M = c I when vec is None); otherwise None."""
    d = len(M)
    if vec is None:
        return M[0, 0] if (M == M[0, 0] * np.eye(d, dtype=int)).all() else None
    y = M.dot(vec)
    return y[0] if all(y[i] == y[0] * vec[i] for i in range(d)) and vec[0] == 1 else None


def gaussian_real(re, im):
    return np.block([[obj(re), -obj(im)], [obj(im), obj(re)]])


def projector_family(vs):
    """v v^* for vectors with Gaussian-integer entries (re, im), written as real matrices."""
    out = []
    for v in vs:
        re = [[a[0] * b[0] + a[1] * b[1] for b in v] for a in v]
        im = [[a[1] * b[0] - a[0] * b[1] for b in v] for a in v]
        out.append(gaussian_real(re, im))
    return out


def audit_m6_witnesses():
    zero, one, i, mi, m1 = (0, 0), (1, 0), (0, 1), (0, -1), (-1, 0)
    # lower side, 2x2: A_j = I +- sigma
    bloch = [gaussian_real(*z) for z in (
        ([[1, 1], [1, 1]], [[0, 0], [0, 0]]), ([[1, -1], [-1, 1]], [[0, 0], [0, 0]]),
        ([[1, 0], [0, 1]], [[0, -1], [1, 0]]), ([[1, 0], [0, 1]], [[0, 1], [-1, 0]]),
        ([[2, 0], [0, 0]], [[0, 0], [0, 0]]), ([[0, 0], [0, 2]], [[0, 0], [0, 0]]))]
    spin = projector_family([(zero, one, i), (zero, one, mi), (i, zero, one), (mi, zero, one), (one, i, zero), (one, mi, zero)])
    for name, fam, w, tot, sum_target, val in (
            ("bloch_octahedron_2x2_lower", bloch, Fr(1), -768, 6, Fr(-16, 15)),
            ("spin1_octahedron_3x3_upper", spin, Fr(3, 2), 64, 6, Fr(81, 80))):
        psd = all((A == A.T).all() and psd_pivots(A.tolist())[0] for A in fam)
        S = scalar_of(sum(fam))
        I = np.eye(len(fam[0]), dtype=int).astype(object)
        B, D = scalar_of(brute_W(fam, I)), scalar_of(subset_sum(fam, 6))
        v = Fr(int(B)) * w ** 6 / 720
        record(f"A3.m6.n6.{name}", psd and S * w == sum_target and B == D == tot and v == val,
               psd=psd, sum=str(S * w), brute_sum=str(B), W=str(v))
    files = {(6, "4/9"): "m6_witness_n6_rational.json", (7, "2/5"): "m6_witness_n7_rational.json", (7, "11/27"): None}
    for (n, qs), want in (((6, "4/9"), "-736255/531441"), ((7, "2/5"), "-15939/15625"), ((7, "11/27"), "-418817152/387420489")):
        q = Fr(qs)
        den = q.denominator * n
        f = [[Fr(int(i == j)) - Fr(1, n) for i in range(n)] for j in range(n)]
        Aq = [[[Fr(int(a == b)) + q * (f[j][a] + f[j][b]) for b in range(n)] for a in range(n)] for j in range(n)]
        A = [obj([[int(e * den) for e in r] for r in M]) for M in Aq]
        exact_int = all(Fr(int(A[j][a, b]), den) == Aq[j][a][b] for j in range(n) for a in range(n) for b in range(n))
        psd = all(psd_pivots(M)[0] for M in Aq)
        unital = scalar_of(sum(A)) == n * den
        ones = obj([[1]] * n)
        # brute force over all injective 6-tuples, acting on the all-ones vector
        cnt, tot, memo = 0, ones * 0, {}
        for t in itertools.permutations(range(n), 6):
            y = PREFIX(A, t, ones, memo)
            tot = tot + y
            cnt += 1
        brute = Fr(int(tot[0, 0]), den ** 6 * cnt)
        const = all(tot[r, 0] == tot[0, 0] for r in range(n))
        dp = Fr(int(scalar_of(subset_sum(A, 6), obj([1] * n))), den ** 6 * cnt)
        al, C = Fr(1), Fr(0)                       # step matrix [[1, -q/n], [q n, 1]]
        for _ in range(6):
            al, C = al - q * C / n, C + q * n * al
        closed = sum((-1) ** k * math.comb(6, 2 * k) * q ** (2 * k) for k in range(4))      # Re (1 + i q)^6
        ok = exact_int and psd and unital and const and cnt == math.perm(n, 6) and brute == dp == al == closed == Fr(want) and abs(brute) > 1
        if files[(n, qs)]:
            js = json.load(open(os.path.join(WS, files[(n, qs)])))
            ok = ok and [[[Fr(e) for e in r] for r in M] for M in js["matrices"]] == Aq and Fr(js["quotient"]) == brute
        record(f"A3.m6.n{n}.desa_q_{qs.replace('/', '_')}", ok, tuples=cnt, W1=str(brute), psd=psd, sum_is_nI=unital,
               step_lemma=str(al), closed_form=str(closed), file=files[(n, qs)] or "none (value only in the blueprint)")


def PREFIX(A, t, one, memo):
    """A_t1 ... A_tm * one, memoised on suffixes; memo belongs to one family."""
    if not t:
        return one
    if t not in memo:
        memo[t] = A[t[0]].dot(PREFIX(A, t[1:], one, memo))
    return memo[t]


def audit_wv():
    allok, any_unital = True, []
    for k, n in ((7, 7), (8, 8), (8, 9)):
        js = json.load(open(os.path.join(WS, f"wv_witness_{k}_{n}_rational.json")))
        g, q, den = Fr(js["g"]), Fr(js["q"]), js["denominator"]
        f = [[Fr(int(i == j)) - Fr(1, n) for i in range(n)] for j in range(n)]
        Bq = [[[Fr(int(a == b)) + (g - 1) * (Fr(1, n) + Fr(n, n - 1) * f[j][a] * f[j][b]) + q * (f[j][a] + f[j][b])
                for b in range(n)] for a in range(n)] for j in range(n)]
        B = [obj([[int(e * den) for e in r] for r in M]) for M in Bq]
        built = all(Fr(int(B[j][a, b]), den) == Bq[j][a][b] for j in range(n) for a in range(n) for b in range(n))
        built = built and [M.tolist() for M in B] == js["integer_matrices"]
        psd = all(psd_pivots(M)[0] for M in Bq)
        unital, unital2 = scalar_of(sum(B)), scalar_of(sum(M.dot(M) for M in B))
        ones = obj([1] * n)
        Sum = subset_sum(B, k, palindromic=True)
        ewo = Fr(int(scalar_of(Sum, ones)), den ** (2 * k) * math.perm(n, k))
        brute = None
        if n == 7:                                  # <1, E_wo 1>/n = mean |B_i1 ... B_ik 1|^2 / n, tuple by tuple
            tot, memo = 0, {}
            for t in itertools.permutations(range(n)):
                y = PREFIX(B, t, ones, memo)
                tot += int(y.dot(y))
            brute = Fr(tot, n * math.perm(n, k) * den ** (2 * k))
        # scalar recursion on y = al 1 + sum beta_s f_s : C = sum beta, S2 = sum beta^2
        al, C, S2 = Fr(1), Fr(0), Fr(0)
        for _ in range(k):
            be = q * n * al - (g - 1) * C / (n - 1)
            al, C, S2 = g * al - q * C / n, C + be, S2 + be * be
        rec = al * al + (S2 - C * C / n) / n
        X = np.eye(n, dtype=int).astype(object)     # with replacement: X -> (1/n) sum B X B
        for _ in range(k):
            X = sum(M.dot(X).dot(M) for M in B)
        b = X[0, 1]
        form = all(X[r, c] == (X[0, 0] if r == c else b) for r in range(n) for c in range(n))
        e1, e2 = X[0, 0] - b + n * b, X[0, 0] - b   # the two eigenvalues of aI + bJ
        ewr = Fr(int(max(abs(e1), abs(e2))), den ** (2 * k) * n ** k)
        ratio = ewo / ewr
        ok = built and psd and form and ewo == rec and brute in (None, ewo) and ratio > 1 \
            and Fr(js["quotient_Ewo"]) == ewo and Fr(js["norm_Ewr"]) == ewr
        allok &= ok
        any_unital.append(unital is not None or unital2 is not None)
        record(f"A3.wv.{k}_{n}", ok, psd=psd, E_wo_quotient=str(ewo), E_wo_float=float(ewo), norm_E_wr_float=float(ewr),
               ratio=float(ratio), ratio_minus_1_exact=str(ratio - 1), brute_force_matches=brute == ewo if n == 7 else "subset recursion only",
               sum_B_is_cI=unital is not None, sum_B2_is_cI=unital2 is not None, E_wo_exceeds_1=ewo > 1)
    OBS["wv_witnesses_unital"] = any_unital
    return allok


def audit_quoted_values():
    """Other exact values quoted in the blueprint: De Sa at q^2 = 1/(n-1) and the Q(sqrt 2) family."""
    a6 = lambda n: sum((-1) ** k * math.comb(6, 2 * k) * Fr(1, n - 1) ** k for k in range(4))
    record("A3.quoted.desa_exact", a6(6) == Fr(-176, 125) and a6(7) == Fr(-235, 216) and abs(a6(8)) < 1,
           n6=str(a6(6)), n7=str(a6(7)), n8=str(a6(8)))
    mul = lambda x, y: (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    add = lambda x, y, c=1: (x[0] + c * y[0], x[1] + c * y[1])
    got = {}
    for k, n in ((7, 7), (8, 8), (8, 9)):
        # B_j = square root of I + (1 z^T + z 1^T)-type matrix: g = 1/sqrt 2, q^2 = 1/(2(n-1)), sum B_j^2 = nI, E_wr = I
        g, q2 = (Fr(0), Fr(1, 2)), Fr(1, 2 * (n - 1))
        al, C, S2 = (Fr(1), Fr(0)), (Fr(0), Fr(0)), (Fr(0), Fr(0))       # C, S2 in units of qn, (qn)^2
        for _ in range(k):
            h = mul(add(g, (Fr(1), Fr(0)), -1), C)
            be = add(al, h, Fr(-1, n - 1))
            al, C, S2 = add(mul(g, al), C, -q2), add(C, be), add(S2, mul(be, be))
        v = add(mul(al, al), add(S2, mul(C, C), Fr(-1, n)), q2 * n)
        got[(k, n)] = v
    want = {(7, 7): (Fr(10361956307, 11609505792), Fr(1066188193, 11609505792)),
            (8, 9): (Fr(31979664678265, 35184372088832), Fr(2421469045629, 35184372088832))}
    fl = {f"{k}_{n}": float(v[0]) + float(v[1]) * math.sqrt(2) for (k, n), v in got.items()}
    record("A3.quoted.sqrt2_values", all(got[z] == want[z] for z in want) and abs(fl["8_8"] - 1.105367) < 1e-6, **fl)
    pats = patterns(7, False)
    classes = {frozenset({w, canon(w[::-1], ())[0]}) for w in pats}
    record("A3.quoted.equation_count", len(classes) == 636 and 1008 - 636 == 372, reversal_classes=len(classes))


# ------------------------------------------------------------------ Audit 4: size statistics
def size_stats(c):
    raw = c["raw"]["kernel"]
    nz = sum(1 for e in raw for z in e["num"] if Fr(z) != 0)
    ints = [p for X in c["K"] for p in c["K"][X].values()]
    # entries of the form (a + b x) D(x)
    simple = coeffs = maxbits = 0
    for e in raw:
        p = c["K"][e["X"]][canon(e["u"], e["v"])]
        a = p[0] if p else 0
        b = (p[1] if len(p) > 1 else 0) - a * DEN[1]
        if trim(padd(pmul([a, b], DEN), p, -1)) == []:
            simple += 1
            maxbits = max(maxbits, abs(a).bit_length(), abs(b).bit_length())
            coeffs += (a != 0) + (b != 0)
    top = all(c["K"]["Ak"][key] == c["K"]["A0"][unmark(key)] for key in c["K"]["Ak"] if len(key[0]) == len(key[1]) == 3)
    OBS[f"size_{c['side']}"] = {
        "kernel_entries": len(raw), "zero_entries": sum(1 for e in raw if all(Fr(z) == 0 for z in e["num"])),
        "nonzero_coefficients": nz, "max_degree_in_x": max(len(p) - 1 for p in ints), "common_denominator": str(c["scale"]),
        "max_bits_after_clearing": max(abs(z).bit_length() for p in ints for z in p),
        "entries_equal_to_(a+b/n)": simple, "their_nonzero_integers": coeffs, "their_max_bits": maxbits,
        "distinct_nonzero_entries": len({tuple(p) for p in ints if p}),
        "K1_cubic_cubic_equals_K0": top,
        "positivity_integers_upper_triangle": sum((t["deg"] + 1) * t["size"] * (t["size"] + 1) // 2 * (t["intervals"] or 1) for t in c["table"].values())}
    print("[INFO] size", c["side"], json.dumps(OBS[f"size_{c['side']}"]), flush=True)


def unmark(key):
    return canon(tuple("m" if z == "k" else z for z in key[0]), tuple("m" if z == "k" else z for z in key[1]))


def main():
    certs = {s: load(s) for s in "LU"}
    fulls = {n: Full(n) for n in (7, 8, 9)}
    print(f"[INFO] {time.time()-T0:.1f}s loaded", flush=True)
    audit_identity(certs, fulls)
    audit_reps()
    for c in certs.values():
        audit_blocks(c)
    audit_full(certs, fulls)
    audit_controls(certs, fulls)
    audit_m6_witnesses()
    audit_wv()
    audit_quoted_values()
    for c in certs.values():
        size_stats(c)
    bad = [k for k, v in RESULTS.items() if not v["pass"]]
    out = {"all_pass": not bad, "failed": bad, "n_checks": len(RESULTS), "seconds": round(time.time() - T0, 1),
           "results": RESULTS, "observations": OBS}
    if len(sys.argv) == 3 and sys.argv[1] == "--json":
        with open(sys.argv[2], "w") as fh:
            json.dump(out, fh, indent=1, default=str)
    print(f"SUMMARY: {len(RESULTS)-len(bad)}/{len(RESULTS)} checks passed in {out['seconds']}s; failed: {bad}", flush=True)
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
