"""Second hostile referee for m = 8.  Standalone: stdlib + numpy, no project import.

W = n^8/(n)_8 * sum over distinct indices of A_i1...A_i8,  A_i PSD, A_0 = I - sum A_i PSD.
Certificate meaning (tested below, not assumed):
  I +- W = sum K0(u,v) u* A_0 v + sum_k sum K1^(k)(u,v) u* A_k v
  K0(u,v), K1^(k)(u,v) = num(1/n)/prod (1-j/n)^e_j, one value per orbit of (u,v), no other weight.

Check 1: free-algebra identity, random complex matrices.
Check 2: isotypic blocks from Young character projectors, symbolic in N; expansion in
         s = n - n0; each coefficient matrix by Fraction LDL^T and by dyadic SDD.
Check 3: counterexamples, exact (Fractions, and full-matrix subset DP by CRT).
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, factorial, gcd, lcm
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WS = os.environ.get("M8_R2_DIR", os.path.join(ROOT, "workspace"))   # override: tampered copies only
N0 = {"L": 14, "U": 11}
SIGN = {"L": 1, "U": -1}          # I + W >= 0 (L), I - W >= 0 (U)
SHAPES = [(), (1,), (2,), (1, 1), (3,), (2, 1), (1, 1, 1),
          (4,), (3, 1), (2, 2), (2, 1, 1), (1, 1, 1, 1)]
MULT = {"A0": [5, 10, 10, 10, 5, 10, 5, 1, 3, 2, 3, 1],
        "Ak": [15, 30, 25, 25, 9, 18, 9, 1, 3, 2, 3, 1]}


# ---------------------------------------------------------------- polynomials (low degree first)
def padd(a, b):
    if len(a) < len(b):
        a, b = b, a
    r = list(a)
    for i, y in enumerate(b):
        r[i] += y
    return r


def pmul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def peval(a, x):
    r = 0
    for c in reversed(a):
        r = r * x + c
    return r


def pshift(a, h):
    """a(t + h)"""
    r = []
    for c in reversed(a):
        r = padd(pmul(r, [h, 1]), [c])
    return r


def falling(start, k):
    """(t - start)(t - start - 1)... k factors"""
    r = [1]
    for i in range(k):
        r = pmul(r, [-(start + i), 1])
    return r


# ---------------------------------------------------------------- certificate reading
TYPES = {"A0": [(r, None) for r in range(5)],
         "Ak": [(r, None) for r in range(5)] + [(l, p) for l in range(1, 5) for p in range(l)]}
RANK = {X: [l - (p is not None) for l, p in TYPES[X]] for X in TYPES}


def matchings(r, s):
    """injective partial maps from positions of v (s of them) to positions of u (r); -1 = free"""
    out = []

    def rec(pre, used):
        if len(pre) == s:
            out.append(tuple(pre))
            return
        rec(pre + [-1], used)
        for i in range(r):
            if i not in used:
                rec(pre + [i], used | {i})
    rec([], frozenset())
    return out


def orbit_key(X, u, v):
    """(type of u, type of v, matching)"""
    ty = []
    for w in (u, v):
        assert len(set(w)) == len(w) <= 4
        ty.append(TYPES[X].index((len(w), w.index("k") if "k" in w else None)))
    a = [x for x in u if x != "k"]
    b = [x for x in v if x != "k"]
    return ty[0], ty[1], tuple(a.index(x) if x in a else -1 for x in b)


def flip(key, X):
    i, j, phi = key
    inv = [-1] * RANK[X][i]
    for q, p in enumerate(phi):
        if p >= 0:
            inv[p] = q
    return j, i, tuple(inv)


def load_cert(side):
    with open(os.path.join(WS, f"m8_p0_uniform_cert_{side}.json"), encoding="utf8") as fh:
        return parse_cert(json.load(fh))


def parse_cert(js):
    """Every c is P(n)/(scale * den(n)); P has integer coefficients; den = n^a prod (n-j)^e_j."""
    e = js["e"]
    assert e[0] == 0
    M = max(max(len(k["num"]) for k in js["kernel"]) - 1, sum(e))
    scale = 1
    for k in js["kernel"]:
        for q in k["num"]:
            scale = lcm(scale, F(q).denominator)
    ker = {"A0": {}, "Ak": {}}
    dup = 0
    for k in js["kernel"]:
        P = [0] * (M + 1)
        for i, q in enumerate(k["num"]):
            P[M - i] = int(F(q) * scale)
        key = orbit_key(k["X"], k["u"], k["v"])
        fk = flip(key, k["X"])
        dup += (key in ker[k["X"]]) or (fk in ker[k["X"]])
        ker[k["X"]][key] = P
        ker[k["X"]][fk] = P
    den = [0] * (M - sum(e)) + [1]
    for j, m in enumerate(e):
        for _ in range(m):
            den = pmul(den, [-j, 1])
    return {"ker": ker, "scale": scale, "den": den, "dup": dup, "n": len(js["kernel"]), "e": e}


def all_orbits(X):
    R = RANK[X]
    return [(i, j, phi) for i in range(len(R)) for j in range(len(R)) for phi in matchings(R[i], R[j])]


def words_of(X, key):
    """representative words; ordinary letters 0.., k is the string 'k'"""
    i, j, phi = key
    r = RANK[X][i]
    u = list(range(r))
    v, nxt = [], r
    for p in phi:
        if p >= 0:
            v.append(p)
        else:
            v.append(nxt)
            nxt += 1
    for w, t in ((u, i), (v, j)):
        if TYPES[X][t][1] is not None:
            w.insert(TYPES[X][t][1], "k")
    return u, v, nxt


# ---------------------------------------------------------------- Check 1: identity
def pat(w):
    d = {}
    return tuple(d.setdefault(x, len(d)) for x in w)


def expand(cert):
    """pattern -> integer polynomial (coefficient times scale*den)"""
    acc = {}

    def put(w, P, sg):
        w = pat(w)
        old = acc.get(w)
        acc[w] = [sg * x for x in P] if old is None else [a + sg * b for a, b in zip(old, P)]
    for key, P in cert["ker"]["A0"].items():
        u, v, m = words_of("A0", key)
        put(u[::-1] + v, P, 1)
        for a in range(m + 1):                 # A_0 = I - sum_a A_a ; a = m is a letter not in u, v
            put(u[::-1] + [a] + v, P, -1)
    for key, P in cert["ker"]["Ak"].items():
        u, v, _ = words_of("Ak", key)
        put(u[::-1] + ["k"] + v, P, 1)
    return acc


def residuals(cert, sign, acc=None):
    """number of patterns whose residual (times scale*den*(n)_8/n) is not the zero polynomial"""
    acc = expand(cert) if acc is None else acc
    bad = 0
    top = tuple(range(8))
    for w in set(acc) | {(), top}:
        tot = pmul(acc.get(w, []), falling(1, 7))
        if w == ():
            tot = padd(tot, [-cert["scale"] * x for x in pmul(cert["den"], falling(1, 7))])
        if w == top:                                   # n^8/(n)_8 = n^7/((n-1)...(n-7))
            tot = padd(tot, [-sign * cert["scale"] * x for x in [0] * 7 + cert["den"]])
        bad += any(tot)
    return bad


def growth_strings(L):
    out = [()]
    for _ in range(L):
        out = [w + (x,) for w in out for x in range((max(w) + 1 if w else 0) + 1)]
    return out


def cuttable(w):
    inj = lambda z: len(set(z)) == len(z) <= 4
    L = len(w)
    return any(inj(w[:i]) and inj(w[i:]) for i in range(L + 1)) or \
        any(inj(w[:i]) and inj(w[i + 1:]) for i in range(L))


def task_identity(side):
    out = []
    cert = load_cert(side)
    want = {X: set(all_orbits(X)) for X in TYPES}
    out.append((f"{side}: 1795 entries, no duplicate, all 499 + 2885 ordered orbits present",
                cert["n"] == 1795 and cert["dup"] == 0 and
                all(set(cert["ker"][X]) == want[X] for X in TYPES) and
                (len(want["A0"]), len(want["Ak"])) == (499, 2885), ""))
    out.append((f"{side}: the denominator is n^a prod (n-j)^e_j with 1 <= j <= 7, positive for n >= 8",
                len(cert["e"]) == 8 and all(x >= 0 for x in cert["e"]) and
                all(x > 0 for x in ptrim(pshift(cert["den"], 8))), f"e = {cert['e']}"))
    acc = expand(cert)
    pats = [w for L in range(10) for w in growth_strings(L)]
    reach = {w for w in pats if cuttable(w)}
    out.append((f"{side}: patterns receiving a term = patterns with a cut rev(u)v or rev(u)av",
                set(acc) == reach and len(pats) == 26443, f"{len(reach)} of {len(pats)}"))
    out.append((f"{side}: no unreachable pattern receives any term",
                not any(w in acc for w in pats if w not in reach), f"{len(pats) - len(reach)} unreachable"))
    r = residuals(cert, SIGN[side], acc)
    out.append((f"{side}: residual is the zero rational function on every pattern", r == 0, f"nonzero: {r}"))
    r = residuals(cert, -SIGN[side], acc)
    out.append((f"{side}: control, wrong sign rejected", r > 0, f"nonzero: {r}"))
    keys = [("A0", (0, 0, ())), ("A0", (4, 4, (0, 1, 2, 3))), ("Ak", (4, 4, (-1,) * 4)), ("Ak", (1, 2, (0, -1)))]
    good = 0
    for X, key in keys:
        old = cert["ker"][X][key]
        for kk in {key, flip(key, X)}:
            cert["ker"][X][kk] = [old[0]] + [old[1] + 1] + old[2:]
        good += residuals(cert, SIGN[side]) > 0
        for kk in {key, flip(key, X)}:
            cert["ker"][X][kk] = old
    out.append((f"{side}: control, tampered coefficient rejected", good == len(keys), f"{good}/{len(keys)}"))
    return out


# ---------------------------------------------------------------- Check 1: matrices
def subset_dp_float(A, n, m):
    """sum over distinct i1..im of A_i1...A_im"""
    d = A.shape[1]
    cur = {0: np.eye(d, dtype=complex)}
    for _ in range(m):
        new = {}
        for S, B in cur.items():
            for i in range(n):
                if not S >> i & 1:
                    T = S | 1 << i
                    C = A[i] @ B
                    if T in new:
                        new[T] += C
                    else:
                        new[T] = C
        cur = new
    return sum(cur.values())


def word_tensors(X, A, letters, k):
    """for each word type: products as array [a1..ar, d, d], zero on repeated letters"""
    d = A.shape[1]
    N = len(letters)
    base = A[letters]
    res = []
    for (l, kp), r in zip(TYPES[X], RANK[X]):
        T = np.eye(d, dtype=complex)
        ax = 0
        for pos in range(l):
            if pos == kp:
                T = T @ A[k]
            else:
                T = (T[..., None, :, :] @ base)
                ax += 1
        if r > 1:
            idx = np.indices((N,) * r)
            ok = np.ones((N,) * r, bool)
            for i, j in combinations(range(r), 2):
                ok &= idx[i] != idx[j]
            T = T * ok[..., None, None]
        res.append(T)
    return res


def moebius(q):
    """exact-match coefficients -> coefficients of the indicators v_i = u_psi(i)"""
    out = {}
    for (i, j, psi) in q:
        dom = [t for t, p in enumerate(psi) if p >= 0]
        tot = 0.0
        for z in range(1 << len(dom)):
            phi = list(psi)
            for b, t in enumerate(dom):
                if z >> b & 1:
                    phi[t] = -1
            tot += (-1) ** bin(z).count("1") * q[(i, j, tuple(phi))]
        out[(i, j, psi)] = tot
    return out


def rhs_part(X, qhat, A, letters, k, mid):
    d = A.shape[1]
    Ts = word_tensors(X, A, letters, k)
    right, left = {}, {}
    for t, T in enumerate(Ts):
        r = RANK[X][t]
        for c in range(r + 1):
            for S in combinations(range(r), c):
                M = T.sum(axis=tuple(x for x in range(r) if x not in S)) if c < r else T
                right[t, S] = (mid @ M).reshape(-1, d)
                left[t, S] = M
    G = np.zeros((d, d), complex)
    cache = {}
    for (i, j, psi), co in qhat.items():
        dom = tuple(t for t, p in enumerate(psi) if p >= 0)
        img = tuple(psi[t] for t in dom)
        kk = (i, img)
        if kk not in cache:
            S = tuple(sorted(img))
            M = left[i, S].transpose([S.index(p) for p in img] + [len(S), len(S) + 1])
            cache[kk] = M.reshape(-1, d).conj().T
        G += co * (cache[kk] @ right[j, dom])
    return G


def task_matrix(arg):
    side, n, d, slack, seed = arg
    rng = np.random.default_rng(seed)
    B = rng.normal(size=(n + 1, d, d)) + 1j * rng.normal(size=(n + 1, d, d))
    B = B @ B.conj().transpose(0, 2, 1) + 0.05 * np.eye(d)
    B *= rng.uniform(0.2, 1.8, size=(n + 1, 1, 1))
    if not slack:
        B[n] = 0
    w, V = np.linalg.eigh(B.sum(0))
    H = (V / np.sqrt(w)) @ V.conj().T
    B = H @ B @ H
    B = (B + B.conj().transpose(0, 2, 1)) / 2
    A = B[:n]
    A0 = np.eye(d) - A.sum(0)
    ff = 1
    for i in range(8):
        ff *= n - i
    lhs = np.eye(d) + SIGN[side] * subset_dp_float(n * A, n, 8) / ff
    cert = load_cert(side)
    scale = cert["scale"] * peval(cert["den"], n)
    qh = {}
    for X in TYPES:
        qh[X] = moebius({key: float(F(peval(P, n), scale)) for key, P in cert["ker"][X].items()})
    parts = [rhs_part("A0", qh["A0"], A, list(range(n)), None, A0)]
    for k in range(n):
        parts.append(rhs_part("Ak", qh["Ak"], A, [i for i in range(n) if i != k], k, A[k]))
    err = float(np.abs(lhs - sum(parts)).max())
    mins = [float(np.linalg.eigvalsh((p + p.conj().T) / 2)[0]) for p in parts]
    a0 = float(np.linalg.eigvalsh(A0)[0])
    ok = err < 1e-12 and min(mins[1:]) > 0 and (mins[0] > 0 if slack else abs(mins[0]) < 1e-12) and \
        (a0 > 1e-3 if slack else abs(a0) < 1e-12)
    return [(f"{side}: random complex tuple n={n} d={d} A0 {'> 0' if slack else '= 0'}: identity, "
             f"and all {n + 1} summands >= 0", ok,
             f"err={err:.1e} min over k={min(mins[1:]):.2e} A0 part={mins[0]:.1e}")]


def task_dp_selftest(_):
    rng = np.random.default_rng(5)
    A = rng.normal(size=(5, 2, 2)) + 1j * rng.normal(size=(5, 2, 2))
    ref = sum(A[a] @ A[b] @ A[c] @ A[e] for a, b, c, e in permutations(range(5), 4))
    e = np.abs(ref - subset_dp_float(A, 5, 4)).max()
    return [("subset DP equals the literal sum over injective words (n=5, length 4)", e < 1e-11, f"{e:.1e}")]


# ---------------------------------------------------------------- characters
def partitions(n, mx=None):
    mx = n if mx is None else mx
    if n == 0:
        yield ()
        return
    for a in range(min(n, mx), 0, -1):
        for p in partitions(n - a, a):
            yield (a,) + p


@lru_cache(None)
def mn(lam, cyc):
    """Murnaghan-Nakayama through first-column hook lengths"""
    if not cyc:
        return 1 if not lam else 0
    k, rest = cyc[0], cyc[1:]
    beta = [lam[i] + len(lam) - 1 - i for i in range(len(lam))]
    tot = 0
    for i, b in enumerate(beta):
        t = b - k
        if t < 0 or t in beta:
            continue
        sg = (-1) ** sum(1 for x in beta if t < x < b)
        nb = sorted(beta[:i] + beta[i + 1:] + [t], reverse=True)
        nl = tuple(x for x in (nb[j] - (len(nb) - 1 - j) for j in range(len(nb))) if x > 0)
        tot += sg * mn(nl, rest)
    return tot


def zee(nu):
    r = 1
    for a in set(nu):
        r *= a ** nu.count(a) * factorial(nu.count(a))
    return r


@lru_cache(None)
def charpoly(mu):
    """chi_(N-c,mu) = sum_nu coef[nu] prod_i C(X_i, m_i(nu)); Jacobi-Trudi along the first row.
    Valid for every N with N - c >= mu_1."""
    c = sum(mu)
    out = {}
    for j in range(c + 1):
        for nu in partitions(c - j):
            th = sum(F((-1) ** (j - len(t)), zee(t)) * mn(mu, tuple(sorted(nu + t, reverse=True)))
                     for t in partitions(j))
            if th:
                out[nu] = (-1) ** j * th
    assert all(v.denominator == 1 for v in map(F, out.values()))
    return {k: int(v) for k, v in out.items()}


def charpoly_value(mu, cyc):
    tot = 0
    for nu, co in charpoly(mu).items():
        t = co
        for a in set(nu):
            t *= comb(cyc.count(a), nu.count(a))
        tot += t
    return tot


def dim_poly(mu):
    """dimension of S^(N-c,mu) as a polynomial in N: only nu = 1^q contributes at the identity"""
    r = []
    for nu, co in charpoly(mu).items():
        if all(a == 1 for a in nu):
            r = padd(r, [F(co * x, factorial(len(nu))) for x in falling(0, len(nu))])
    return r


# mean over {g in S_N : g b_i = a_i} ------------------------------------------------
def edge_type(edges):
    """edges b -> a (injective both ways); canonical form (cycle lengths, path lengths in edges)"""
    f = dict(edges)
    im = set(f.values())
    cyc, path, seen = [], [], set()
    for s in f:
        if s not in im:
            x, l = s, 0
            while x in f:
                seen.add(x)
                x = f[x]
                l += 1
            path.append(l)
    for s in f:
        if s not in seen:
            x, l = s, 0
            while x not in seen:
                seen.add(x)
                x = f[x]
                l += 1
            cyc.append(l)
    return tuple(sorted(cyc)), tuple(sorted(path))


@lru_cache(None)
def mean_cycles(ty, nu):
    """mean of prod C(X_i, m_i(nu)): returns {(anonymous points used, new edges): Fraction}"""
    f, nxt = {}, 0
    for l in ty[0]:
        for i in range(l):
            f[nxt + i] = nxt + (i + 1) % l
        nxt += l
    for l in ty[1]:
        for i in range(l):
            f[nxt + i] = nxt + i + 1
        nxt += l + 1
    im = set(f.values())
    out = {}

    def cycle(ci, used, an, ne):
        if ci == len(nu):
            out[an, ne] = out.get((an, ne), 0) + 1
            return
        for s in range(nxt):
            if s not in used:
                walk(ci, s, s, nu[ci] - 1, used | {s}, an, ne)
        walk(ci, "s", "s", nu[ci] - 1, used, an + 1, ne)   # start at an anonymous point

    def walk(ci, s, x, left, used, an, ne):
        if x in f:
            y = f[x]
            if left == 0:
                if y == s:
                    cycle(ci + 1, used, an, ne)
            elif y not in used:
                walk(ci, s, y, left - 1, used | {y}, an, ne)
            return
        if left == 0:
            if s not in im:
                cycle(ci + 1, used, an, ne + 1)
            return
        for y in range(nxt):
            if y not in used and y not in im:
                walk(ci, s, y, left - 1, used | {y}, an, ne + 1)
        walk(ci, s, "anon", left - 1, used, an + 1, ne + 1)
    cycle(0, frozenset(), 0, 0)
    return {k: F(v, zee(nu)) for k, v in out.items()}, nxt


@lru_cache(None)
def mean_char(mu, ty):
    """polynomial E(N) with  mean of chi_(N-c,mu) over the coset = E(N)/((N-r)(N-r-1)...), |mu| factors,
    r = number of prescribed edges."""
    r = sum(ty[0]) + sum(ty[1])
    c = sum(mu)
    tot = []
    for nu, co in charpoly(mu).items():
        dist, named = mean_cycles(ty, nu)
        for (an, ne), w in dist.items():
            assert ne <= c
            p = pmul(falling(named, an), falling(r + ne, c - ne))
            tot = padd(tot, [co * w * x for x in p])
    return tuple(ptrim(tot))


def task_chars(N):
    out = []
    P = list(partitions(N))
    tab = np.array([[mn(l, c) for c in P] for l in P], dtype=object)
    wt = np.array([factorial(N) // zee(c) for c in P], dtype=object)
    G = (tab * wt) @ tab.T
    out.append((f"S_{N}: Murnaghan-Nakayama table satisfies row orthogonality",
                all(G[i, j] == (factorial(N) if i == j else 0) for i in range(len(P)) for j in range(len(P))),
                f"{len(P)} classes"))
    ok = all(charpoly_value(mu, c) == mn((N - sum(mu),) + mu, c) for mu in SHAPES for c in P)
    out.append((f"S_{N}: the 12 symbolic characters agree with Murnaghan-Nakayama on every class", ok, ""))
    return out


def inj(c, N):
    P = list(permutations(range(N), c))
    return np.array(P, dtype=np.int64).reshape(len(P), c)


def code_matrix(a, b):
    """bit (i, j) set iff a_i = b_j"""
    C = np.zeros((len(a), len(b)), np.int32)
    for i in range(a.shape[1]):
        for j in range(b.shape[1]):
            C |= (a[:, None, i] == b[None, :, j]).astype(np.int32) << (i * b.shape[1] + j)
    return C


def code_of(phi, s):
    return sum(1 << (p * s + j) for j, p in enumerate(phi) if p >= 0)


def task_projector(arg):
    """p_lam as explicit matrices on injective c-tuples: idempotent, sum idempotent (so orthogonal),
    trace = dim * f_mu, and S_c acts on the multiplicity space by chi_mu"""
    N, c = arg
    mus = [m for m in SHAPES if sum(m) == c]
    pts = inj(c, N)
    C = code_matrix(pts, pts)
    fall = 1
    for i in range(c):
        fall *= N - i
    den2 = 1
    for i in range(c):
        den2 *= N - c - i
    ok = True
    acc, q0 = None, None
    for mu in mus:
        dim = peval(dim_poly(mu), N)
        vals = {}
        for phi in matchings(c, c):
            ty = edge_type([(phi[i] if phi[i] >= 0 else 100 + i, i) for i in range(c)])
            vals[code_of(phi, c)] = F(dim) * peval(mean_char(mu, ty), N) / (fall * den2)
        q = lcm(*[v.denominator for v in vals.values()])
        lut = np.zeros(1 << (c * c))
        for k, v in vals.items():
            lut[k] = float(v * q)
        P = lut[C]
        assert len(pts) * float(np.abs(P).max()) ** 2 < 2 ** 53     # float products are exact
        ok &= bool(np.array_equal(P @ P, q * P)) and np.trace(P) == q * dim * mn(mu, (1,) * c)
        for sig in permutations(range(c)):
            idx = {tuple(p): i for i, p in enumerate(pts.tolist())}
            perm = np.array([idx[tuple(p[list(sig)])] for p in pts])
            ok &= P[perm, np.arange(len(pts))].sum() == q * dim * mn(mu, cycle_type(sig))
        if acc is None:
            acc, q0 = P, q
        else:
            Q = lcm(q0, q)
            acc, q0 = acc * (Q // q0) + P * (Q // q), Q
    assert len(pts) * float(np.abs(acc).max()) ** 2 < 2 ** 53
    ok &= bool(np.array_equal(acc @ acc, q0 * acc))
    return [(f"S_{N}, tuples of length {c}: Young projectors idempotent, mutually orthogonal, right traces "
             f"(exact)", bool(ok), f"{len(mus)} shapes, size {len(pts)}")]


def cycle_type(sig):
    seen, out = set(), []
    for i in range(len(sig)):
        l = 0
        while i not in seen:
            seen.add(i)
            i = sig[i]
            l += 1
        if l:
            out.append(l)
    return tuple(sorted(out, reverse=True))


def task_complete(_):
    out = []
    mult = {}
    for mu in SHAPES:
        c = sum(mu)
        for r in range(5):
            E = mean_char(mu, ((1,) * r, ()))
            D = falling(r, c)
            m = F(E[-1]) / D[-1] if len(E) == len(D) else F(0)
            assert ptrim(padd(E, [-m * x for x in D])) == []       # constant in N
            mult[mu, r] = m
    for X in TYPES:
        got = [int(sum(mult[mu, r] for r in RANK[X])) for mu in SHAPES]
        out.append((f"{X}: multiplicities from characters, constant in N", got == MULT[X], str(got)))
        tot, size = [], []
        for m, mu in zip(got, SHAPES):
            tot = padd(tot, [m * x for x in dim_poly(mu)])
        for r in RANK[X]:
            size = padd(size, falling(0, r))
        out.append((f"{X}: sum of multiplicity*dim = |P0| as polynomials in N (12 shapes are partitions for N >= 8)",
                    ptrim(padd(tot, [-x for x in size])) == [], ""))
    return out


# ---------------------------------------------------------------- rational irreps of S_c
@lru_cache(None)
def irrep(mu):
    c = sum(mu)
    tabs = []

    def rec(rows, k):
        if k > c:
            tabs.append(tuple(map(tuple, rows)))
            return
        for i in range(len(mu)):
            if len(rows[i]) < mu[i] and (i == 0 or len(rows[i - 1]) > len(rows[i])):
                rec([r + [k] if j == i else r for j, r in enumerate(rows)], k + 1)
    rec([[] for _ in mu], 1)
    f = len(tabs)
    gens = []
    for s in range(1, c):
        R = [[F(0)] * f for _ in range(f)]
        for a, T in enumerate(tabs):
            pos = {x: (i, j) for i, row in enumerate(T) for j, x in enumerate(row)}
            d = (pos[s + 1][1] - pos[s + 1][0]) - (pos[s][1] - pos[s][0])
            R[a][a] = F(1, d)
            if abs(d) > 1:
                sw = {s: s + 1, s + 1: s}
                b = tabs.index(tuple(tuple(sw.get(x, x) for x in row) for row in T))
                R[b][a] = F(1) if d > 0 else 1 - F(1, d * d)
        gens.append(np.array(R, dtype=object).reshape(f, f))
    one = np.array([[F(int(i == j)) for j in range(f)] for i in range(f)], dtype=object).reshape(f, f)
    rep = {tuple(range(c)): one}
    todo = [tuple(range(c))]
    while todo:
        g = todo.pop()
        for s in range(c - 1):
            h = list(g)
            h[s], h[s + 1] = h[s + 1], h[s]           # h = g o (s s+1)
            h = tuple(h)
            if h not in rep:
                rep[h] = rep[g] @ gens[s]
                todo.append(h)
    H = sum(m.T @ m for m in rep.values())
    return rep, H, f


def task_irreps(_):
    ok = True
    for mu in SHAPES:
        rep, H, f = irrep(mu)
        c = sum(mu)
        for g in rep:
            ok &= np.trace(rep[g]) == mn(mu, cycle_type(g)) and (rep[g].T @ H @ rep[g] == H).all()
            for h in rep:
                ok &= bool((rep[tuple(g[h[i]] for i in range(c))] == rep[g] @ rep[h]).all())
        ok &= len(rep) == factorial(c) and ldl(H.tolist(), strict=True)[0]
    return [("rational irreps of S_c, c <= 4: homomorphism, characters, invariant positive form", bool(ok), "")]


# ---------------------------------------------------------------- isotypic blocks
def build_block(X, mu, coef):
    """coef: orbit -> integer polynomial in n.  Block of the kernel on the features
    (position subset S of a word type) x (basis of S^mu), each feature averaged over the free letters:
    feature (t,S) is g(w restricted to S)/((N-c)...(N-r+1)), r = letters in t.
    entry = block * (N)_c * (N-c)_c * ((N-c)...(N-3))^2 * mult: one positive factor for all entries (N >= 8)."""
    c = sum(mu)
    R = RANK[X]
    rep, H, f = irrep(mu)
    sig = list(permutations(range(c)))
    inv = {s: tuple(sorted(range(c), key=lambda i: s[i])) for s in sig}
    HR = {s: (H @ rep[inv[s]]) * F(f, factorial(c)) for s in sig}
    feats = [(t, S) for t in range(len(R)) for S in combinations(range(R[t]), c)]
    m = len(feats) * f
    mult = 1
    for M in HR.values():
        for x in M.flat:
            mult = lcm(mult, x.denominator)
    Eden = 1
    B = [[[] for _ in range(m)] for _ in range(m)]
    byt = {}
    for (i, j, phi), P in coef.items():
        # an orbit has (N)_m pairs of words, m = ordinary letters in u and v together
        w = pmul(falling(0, R[i] + sum(p < 0 for p in phi)), pmul(falling(R[i], 4 - R[i]), falling(R[j], 4 - R[j])))
        if X == "Ak":
            w = pshift(w, -1)
        z = np.zeros(len(P) + 16, dtype=object)
        Pw = pmul(P, w)
        z[:len(Pw)] = Pw
        byt.setdefault((i, j), []).append((phi, z))
    raw = {}
    for a, (t, S) in enumerate(feats):
        for b, (t2, S2) in enumerate(feats):
            if b < a:
                continue
            for s in sig:
                grp = {}
                for phi, P in byt.get((t, t2), []):
                    ed = []
                    for i in range(c):
                        p = S2[s[i]]
                        ed.append((phi[p] if phi[p] >= 0 else 100 + p, S[i]))
                    ty = edge_type(ed)
                    grp[ty] = grp[ty] + P if ty in grp else P
                raw[a, b, s] = grp
                for ty in grp:
                    for x in mean_char(mu, ty):
                        Eden = lcm(Eden, F(x).denominator)
    En = {}
    for grp in raw.values():
        for ty in grp:
            if ty not in En:
                p = [int(F(x) * Eden) for x in mean_char(mu, ty)]
                En[ty] = pshift(p, -1) if X == "Ak" else p         # N = n - 1 or N = n
    for (a, b, s), grp in raw.items():
        tot = []
        for ty, P in grp.items():
            tot = padd(tot, pmul(P.tolist(), En[ty]))
        W = HR[s]
        for p in range(f):
            for q in range(f):
                w = int(W[p, q] * mult)
                if w:
                    B[a * f + p][b * f + q] = padd(B[a * f + p][b * f + q], [w * x for x in tot])
    for a in range(len(feats)):
        for b in range(a + 1, len(feats)):
            for p in range(f):
                for q in range(f):
                    B[b * f + q][a * f + p] = B[a * f + p][b * f + q]
    sym = all(ptrim(padd(B[x][y], [-z for z in B[y][x]])) == [] for x in range(m) for y in range(x))
    return B, mult * Eden, sym


def block_value(B, n):
    return [[F(peval(p, n)) for p in row] for row in B]


def gram_coef(X):
    """the identity kernel"""
    return {(t, t, tuple(range(r))): [1] for t, r in enumerate(RANK[X])}


# ---------------------------------------------------------------- positivity tests
def ldl(M, strict):
    """exact LDL^T on Fractions. Returns (ok, pivots)."""
    m = len(M)
    A = [[F(x) for x in r] for r in M]
    piv = []
    for i in range(m):
        d = A[i][i]
        piv.append(d)
        if d < 0 or (d == 0 and (strict or any(A[j][i] != 0 for j in range(i + 1, m)))):
            return False, piv
        if d == 0:
            continue
        for j in range(i + 1, m):
            if A[j][i] != 0:
                l = A[j][i] / d
                for k in range(i + 1, j + 1):
                    if A[k][i] != 0:
                        A[j][k] -= l * A[k][i]
    return True, piv


def dyadic_sdd(C):
    """find a lower-triangular dyadic T with T^t C T strictly diagonally dominant; exact integer test"""
    m = len(C)
    if any(C[i][i] <= 0 for i in range(m)):
        return False, None
    e = [-(C[i][i].bit_length() // 2) for i in range(m)]
    base = max(-x for x in e)
    Cf = np.array([[float(F(C[i][j]) * F(2) ** (e[i] + e[j])) for j in range(m)] for i in range(m)])
    try:
        U = np.linalg.cholesky(Cf[::-1, ::-1])[::-1, ::-1]           # Cf = U U^t, U upper triangular
    except np.linalg.LinAlgError:
        return False, None
    Tf = np.linalg.inv(U).T
    CO = np.array(C, dtype=object)
    for bits in (6, 10, 14, 20, 28, 40):
        T = np.zeros((m, m), dtype=object)
        for i in range(m):
            for j in range(i + 1):
                T[i, j] = int(round(Tf[i, j] * 2 ** bits)) << (e[i] + base)
        S = T.T @ CO @ T
        if all(2 * S[i, i] > sum(abs(x) for x in S[i]) for i in range(m)):
            return all(T[i, i] != 0 for i in range(m)), bits
    return False, None


def cancel(B, roots):
    """divide by the common factors (n - j), j in roots, and by the integer content"""
    m = len(B)
    log = []
    U = [[ptrim(B[i][j]) for j in range(m)] for i in range(m)]
    for r in roots:
        while all(peval(U[i][j], r) == 0 for i in range(m) for j in range(m)):
            for i in range(m):
                for j in range(m):
                    p, q, carry = U[i][j], [], 0
                    for x in reversed(p):
                        carry = carry * r + x
                        q.append(carry)
                    U[i][j] = q[:-1][::-1]
            log.append(r)
    g = 0
    for row in U:
        for p in row:
            for x in p:
                g = gcd(g, x)
    return [[[x // g for x in p] for p in row] for row in U], log


def coef_matrices(B, n0, power):
    """matrices C_0, C_1, ... with n^power * B(n0 + s) = sum C_k s^k"""
    m = len(B)
    pw = [0] * power + [1]
    S = [[None] * m for _ in range(m)]
    for i in range(m):
        for j in range(i + 1):
            S[i][j] = S[j][i] = ptrim(pshift(pmul(pw, B[i][j]), n0)) if B[i][j] else []
    deg = max(len(p) for r in S for p in r)
    return [[[p[k] if k < len(p) else 0 for p in r] for r in S] for k in range(deg)]


def float_pd(C):
    d = [C[i][i] for i in range(len(C))]
    if min(d) <= 0:
        return False
    e = [-(x.bit_length() // 2) for x in d]
    M = np.array([[float(F(C[i][j]) * F(2) ** (e[i] + e[j])) for j in range(len(C))] for i in range(len(C))])
    return np.linalg.eigvalsh(M)[0] > 1e-13


def expansion(B, n0):
    """search (split n1, power p); the float screen only chooses, acceptance is exact"""
    for n1 in (n0, n0 + 1, n0 + 2, n0 + 4, n0 + 8, n0 + 16, n0 + 32):
        for p in range(0, 17):
            Cs = coef_matrices(B, n1, p)
            if all(float_pd(C) for C in Cs):
                return n1, p, Cs
    return None


def to_int(M):
    q = 1
    for r in M:
        for x in r:
            q = lcm(q, F(x).denominator)
    return [[int(x * q) for x in r] for r in M]


def task_block(arg):
    side, X, mi = arg
    mu = SHAPES[mi]
    n0 = N0[side]
    cert = load_cert(side)
    name = f"{side}:{X}_{''.join(map(str, mu)) or 0}"
    out, info = [], {"block": name}
    B, k, sym = build_block(X, mu, cert["ker"][X])
    m = len(B)
    out.append((f"{name}: size = multiplicity, symmetric", m == MULT[X][mi] and sym, str(m)))
    # value just below the threshold; the scale and den(n) are positive there
    low = block_value(B, n0 - 1)
    info["psd_below"] = ldl(low, strict=False)[0]
    pin = side == "U" and X == "Ak" and mu == ()
    if pin:
        z = [[] for _ in range(m)]
        for i in range(m):
            for j in range(m):
                # sum over words of type j = (N)_r * averaged feature; y = n^4 * n^-|w|
                cj = pmul(pshift(falling(0, RANK[X][j]), -1), [0] * (4 - TYPES[X][j][0]) + [1])
                z[i] = padd(z[i], pmul(B[i][j], cj))
        out.append((f"{name}: y_w = n^-|w| in the kernel identically in n", all(ptrim(p) == [] for p in z), ""))
        assert TYPES[X][0] == (0, None)
        B = [r[1:] for r in B[1:]]            # y(empty word) = 1, so the rest PD implies the block PSD
    B, log = cancel(B, range(0, 9))
    found = expansion(B, n0)
    if found is None:
        out.append((f"{name}: expansion found", False, ""))
        return out, info
    n1, p, Cs = found
    okL, okS, npiv, bits = True, True, 0, []
    for C in Cs:
        a, pv = ldl(C, strict=True)
        b, bt = dyadic_sdd(C)
        okL &= a
        okS &= b
        npiv += len(pv)
        bits.append(bt)
    pts = list(range(n0, n1))
    for n in pts:
        M = to_int([[F(peval(q, n)) for q in r] for r in B])
        a, pv = ldl(M, strict=True)
        b, bt = dyadic_sdd(M)
        okL &= a
        okS &= b
        npiv += len(pv)
        bits.append(bt)
    info.update(size=len(B), cancelled=log, start=n1, points=pts, power=p, matrices=len(Cs) + len(pts),
                pivots=npiv, bits=max(x or 0 for x in bits))
    d = f"s=n-{n1}, n^{p}, {len(Cs)} matrices" + (f", points {pts}" if pts else "")
    out.append((f"{name}: every coefficient matrix positive definite, Fraction LDL^T", okL, d))
    out.append((f"{name}: every coefficient matrix has a dyadic lower-triangular T, T^tCT strictly "
                f"diagonally dominant", okS, f"bits <= {info['bits']}"))
    neg = [[-x for x in r] for r in Cs[0]]
    tam = [list(r) for r in Cs[0]]
    if m > 1:
        tam[0][1] = tam[1][0] = tam[0][0] + tam[1][1]       # 2x2 minor becomes negative
    else:
        tam[0][0] = -1
    out.append((f"{name}: control, negated and altered matrices rejected by both tests",
                not (ldl(neg, True)[0] or dyadic_sdd(neg)[0] or ldl(tam, True)[0] or dyadic_sdd(tam)[0]), ""))
    return out, info


def task_gram(arg):
    """features are linearly independent for all N >= 8: Gram matrix positive definite, expansion in N - 8"""
    X, mi = arg
    mu = SHAPES[mi]
    B, _, _ = build_block(X, mu, gram_coef(X))
    m = len(B)
    f = irrep(mu)[2]
    owner = [t for t, r in enumerate(RANK[X]) for _ in range(comb(r, sum(mu)) * f)]
    ok = all(ptrim(B[i][j]) == [] for i in range(m) for j in range(m) if owner[i] != owner[j])
    n0 = 8 + (X == "Ak")
    pows = []
    for t in sorted(set(owner)):
        ix = [i for i in range(m) if owner[i] == t]
        S, _ = cancel([[B[i][j] for j in ix] for i in ix], range(0, 9))
        fd = expansion(S, n0)
        good = fd is not None and all(ldl(C, True)[0] for C in fd[2]) and \
            all(ldl([[F(peval(q, n)) for q in r] for r in S], True)[0] for n in range(n0, fd[0]))
        ok &= good
        pows.append(fd[:2] if fd else None)
    return [(f"{X}_{''.join(map(str, mu)) or 0}: the {m} features are independent for every N >= 8", bool(ok), "")]


def task_spectrum(arg):
    """dense kernel at N = 8 against the 12 blocks, eigenvalues with multiplicity"""
    X, src = arg
    N = 8
    n = N + (X == "Ak")
    if src == "random":
        rng = np.random.default_rng(11)
        coef = {}
        for key in all_orbits(X):
            if key not in coef:
                coef[key] = coef[flip(key, X)] = [int(rng.integers(-1000, 1000))]
        scale = 1
    else:
        cert = load_cert(src)
        coef = cert["ker"][X]
        scale = cert["scale"] * peval(cert["den"], n)
    R = RANK[X]
    off = np.cumsum([0] + [len(inj(r, N)) for r in R])
    Q = np.zeros((off[-1], off[-1]))
    for i, r in enumerate(R):
        for j, r2 in enumerate(R):
            lut = np.zeros(1 << (r * r2))
            for phi in matchings(r, r2):
                lut[code_of(phi, r2)] = float(F(peval(coef[i, j, phi], n), scale))
            Q[off[i]:off[i + 1], off[j]:off[j + 1]] = lut[code_matrix(inj(r, N), inj(r2, N))]
    ev = np.linalg.eigvalsh(Q)
    got = []
    for mu in SHAPES:
        B, k, _ = build_block(X, mu, coef)
        G, kg, _ = build_block(X, mu, gram_coef(X))
        b = np.array([[float(x / scale / k) for x in r] for r in block_value(B, n)])
        g = np.array([[float(x / kg) for x in r] for r in block_value(G, n)])
        Li = np.linalg.inv(np.linalg.cholesky(g))
        got += list(np.linalg.eigvalsh(Li @ b @ Li.T)) * int(peval(dim_poly(mu), N))
    got = np.sort(np.array(got))
    err = float(np.abs(got - ev).max() / np.abs(ev).max()) if len(got) == len(ev) else 9.0
    return [(f"{X}, kernel {src}, N=8: dense spectrum = spectrum of the 12 blocks with multiplicities",
             err < 1e-10, f"size {len(ev)}, rel err {err:.1e}")]


# ---------------------------------------------------------------- Check 3
def witness(side, n, be, ka, ep):
    """A_j = I - be*P + be*n z z^t + ka(1 z^t + z 1^t) on R^n  (P = I - J/n, z = e_j - 1/n);
    the upper side adds the pair space R^C(n,2) with identity and ep (T_j + T_j^t),
    T_j e_l = w_jl = projection of e_{jl} on the S^(n-2,2) part."""
    pairs = list(combinations(range(n), 2)) if side == "upper" else []
    d = n + len(pairs)
    As = []
    for j in range(n):
        z = [F(int(i == j)) - F(1, n) for i in range(n)]
        A = [[F(int(a == b)) for b in range(d)] for a in range(d)]
        for a in range(n):
            for b in range(n):
                A[a][b] += -be * (F(int(a == b)) - F(1, n)) + be * n * z[a] * z[b] + ka * (z[a] + z[b])
        for l in range(n):
            if pairs and l != j:
                for q, pr in enumerate(pairs):
                    w = F(int(set(pr) == {j, l})) - F((j in pr) + (l in pr), n - 2) + F(2, (n - 1) * (n - 2))
                    A[n + q][l] += ep * w
                    A[l][n + q] += ep * w
        As.append(A)
    return As, d


def primes_below(top, need):
    out, p = [], top | 1
    while len(out) < need:
        p -= 2
        if all(p % q for q in range(3, int(p ** 0.5) + 1, 2)):
            out.append(p)
    return out


def dp_full_exact(As, n, d, m=8):
    """exact matrix sum over injective words, by subset DP mod primes and CRT.
    Entries are bounded by (n)_m * n^m since 0 <= A_j <= nI."""
    q = 1
    for A in As:
        for r in A:
            for x in r:
                q = lcm(q, x.denominator)
    ints = [[[int(x * q) for x in r] for r in A] for A in As]
    bound = (q * n) ** m
    for i in range(m):
        bound *= n - i
    pr = primes_below(2 ** 23, bound.bit_length() // 22 + 2)
    masks = [[S for S in range(1 << n) if bin(S).count("1") == k] for k in range(m + 1)]
    pos = [{S: i for i, S in enumerate(ms)} for ms in masks]
    links = []
    for k in range(1, m + 1):
        lk = []
        for i in range(n):
            new = [a for a, S in enumerate(masks[k]) if S >> i & 1]
            lk.append((np.array(new), np.array([pos[k - 1][masks[k][a] ^ (1 << i)] for a in new])))
        links.append(lk)
    res, mod = None, 1
    for p in pr:
        assert d * p * p < 2 ** 53
        Ap = [np.array([[float(x % p) for x in r] for r in A]) for A in ints]
        cur = np.eye(d)[None]
        for lk in links:
            size = max(int(a.max()) for a, _ in lk) + 1
            nxt = np.zeros((size, d, d))
            for i, (new, old) in enumerate(lk):
                nxt[new] += np.fmod(Ap[i] @ cur[old], p)
            cur = np.fmod(nxt, p)
        tot = np.zeros((d, d), dtype=np.int64)
        for Mx in cur:
            tot = (tot + Mx.astype(np.int64)) % p
        tot = tot.astype(object)
        if res is None:
            res, mod = tot, p
        else:
            res = res + mod * (((tot - res) * pow(mod, -1, p)) % p)
            mod *= p
    assert mod > 2 * bound
    return [[F(int(x) - (mod if 2 * x > mod else 0), q ** m) for x in r] for r in res]


def recurrence(n, be, ka, ep, m=8):
    """coefficients of 1, sum of z-coefficients, sum of w-coefficients; does not depend on the order"""
    c, a, b = F(1), F(0), F(0)
    for _ in range(m):
        c, a, b = (c - ka * a / n,
                   ka * n * c + (1 - 2 * be) * a - F(2 * n, (n - 1) * (n - 2)) * ep * b,
                   b + ep * a)
    return c


def task_witness(arg):
    side, idx = arg
    with open(os.path.join(WS, "m8_rational_witnesses.json"), encoding="utf8") as fh:
        js = json.load(fh)
    w = js[side][idx]
    n, be, ka, ep = w["n"], F(w["beta"]), F(w["kappa"]), F(w["e"])
    As, d = witness(side, n, be, ka, ep)
    tag = f"{side} n={n}"
    out = [(f"{tag}: dimension matches the file", d == w["d"], str(d))]
    out.append((f"{tag}: all {n} matrices symmetric and PSD (exact LDL^T)",
                all(A[a][b] == A[b][a] for A in As for a in range(d) for b in range(a)) and
                all(ldl(A, strict=False)[0] for A in As), ""))
    out.append((f"{tag}: sum A_j = n I",
                all(sum(A[a][b] for A in As) == (n if a == b else 0) for a in range(d) for b in range(d)), ""))
    c = recurrence(n, be, ka, ep)
    val = F(w["value"])
    out.append((f"{tag}: recurrence value equals the file and is {'< -1' if side == 'lower' else '> 1'}",
                c == val and (c < -1 if side == "lower" else c > 1), f"{float(c):.9f}"))
    S = dp_full_exact(As, n, d)
    ff = 1
    for i in range(8):
        ff *= n - i
    one = [F(int(a < n)) for a in range(d)]
    W1 = [sum(S[a][b] * one[b] for b in range(d)) / ff for a in range(d)]
    out.append((f"{tag}: full-matrix subset DP gives W 1 = c 1 exactly, W symmetric",
                W1 == [c * x for x in one] and
                all(S[a][b] == S[b][a] for a in range(d) for b in range(a)), ""))
    # literal products along random orders: the 1-coefficient does not depend on the order
    rng = np.random.default_rng(n)
    ok = True
    for _ in range(3):
        x = one
        for i in rng.permutation(n)[:8]:
            x = [sum(As[i][a][b] * x[b] for b in range(d) if x[b]) for a in range(d)]
        ok &= sum(x[:n]) == n * c
    out.append((f"{tag}: literal products in 3 random orders have the same 1-component", bool(ok), ""))
    bad = [list(r) for r in As[0]]
    bad[0][0] -= F(3)
    out.append((f"{tag}: control, altered matrix rejected by LDL^T", not ldl(bad, strict=False)[0], ""))
    return out


def task_dp_exact_selftest(_):
    As, d = witness("lower", 5, F(1, 7), F(1, 3), F(0))
    S = dp_full_exact(As, 5, d, 4)
    ref = np.zeros((d, d), dtype=object)
    O = [np.array(A, dtype=object) for A in As]
    for w in permutations(range(5), 4):
        ref = ref + O[w[0]] @ O[w[1]] @ O[w[2]] @ O[w[3]]
    return [("exact subset DP with CRT equals the literal sum in Fractions (n=5, length 4)",
             bool((ref == np.array(S, dtype=object)).all()), "")]


# ---------------------------------------------------------------- driver
def run(job):
    fn, arg = job
    t = time.time()
    try:
        r = globals()[fn](arg)
    except Exception as ex:          # a crash counts as a failed check
        r = [(f"{fn}{arg}: crashed", False, repr(ex)[:300])]
    info = None
    if isinstance(r, tuple):
        r, info = r
    return fn, r, info, time.time() - t


def main():
    t0 = time.time()
    jobs = [("task_block", (s, X, i)) for s in "UL" for X in ("Ak", "A0") for i in range(12)]
    jobs += [("task_spectrum", (X, s)) for X in ("Ak", "A0") for s in ("random", "L", "U")]
    jobs += [("task_projector", (N, c)) for N in (9, 8) for c in (4, 3, 2, 1)]
    jobs += [("task_identity", s) for s in "LU"]
    seed = 100
    for side, ns in (("U", (11, 12)), ("L", (14, 15))):
        for n in ns:
            for d in (2, 3, 4):
                for slack in (False, True):
                    seed += 1
                    jobs.append(("task_matrix", (side, n, d, slack, seed)))
    jobs += [("task_witness", ("lower", i)) for i in range(6)] + [("task_witness", ("upper", i)) for i in range(3)]
    jobs += [("task_gram", (X, i)) for X in ("Ak", "A0") for i in range(12)]
    jobs += [("task_chars", 8), ("task_chars", 9), ("task_complete", 0), ("task_irreps", 0),
             ("task_dp_selftest", 0), ("task_dp_exact_selftest", 0)]
    group = {"task_identity": "check1", "task_matrix": "check1", "task_dp_selftest": "check1",
             "task_witness": "check3", "task_dp_exact_selftest": "check3"}
    res = {"check1": [], "check2": [], "check3": []}
    blocks, times = [], {}
    with ProcessPoolExecutor(max_workers=12) as ex:
        for fn, r, info, dt in ex.map(run, jobs):
            times[fn] = max(times.get(fn, 0), dt)
            if info:
                blocks.append(info)
            for name, ok, det in r:
                res[group.get(fn, "check2")].append({"check": name, "ok": bool(ok), "detail": det})
                print("PASS" if ok else "FAIL", name, "|", det, flush=True)
    for side, n in (("L", 13), ("U", 10)):
        bad = [b["block"] for b in blocks if b["block"][0] == side and b.get("psd_below") is False]
        ok = len(bad) > 0
        res["check2"].append({"check": f"{side} kernel is not PSD at n = {n}", "ok": ok, "detail": str(bad)})
        print("PASS" if ok else "FAIL", f"{side} kernel is not PSD at n = {n}", "|", bad, flush=True)
    for side in "LU":
        done = [b for b in blocks if b["block"][0] == side and "matrices" in b]
        ok = len(done) == 24
        res["check2"].append({"check": f"{side}: all 24 blocks processed", "ok": ok, "detail": str(len(done))})
    tot = sum(len(v) for v in res.values())
    good = sum(c["ok"] for v in res.values() for c in v)
    print(f"{good}/{tot} checks pass, {time.time() - t0:.1f} s; slowest task per kind:",
          {k: round(v, 1) for k, v in times.items()}, flush=True)
    passed = good == tot
    verdict = {
        "phase": "step20_m8_referee_round2",
        "verdict": "PASS" if passed else "FAIL",
        "passed": passed,
        "claims": {"lower": "W >= -I for all d iff n >= 14 (n >= 8)",
                   "upper": "W <= I for all d iff n >= 11 (n >= 8)",
                   "norm": "|W| <= 1 for all d iff n >= 14 (n >= 8)"},
        "cleared_for_paper": passed,
        "checks_total": tot, "checks_passed": good,
        "checks_by_part": {k: len(v) for k, v in res.items()},
        "exit_code": 0 if passed else 1, "seconds": round(time.time() - t0, 1),
        "blocks": blocks, "checks": res,
    }
    with open(os.path.join(WS, "m8_referee_r2_verdict.json"), "w", encoding="utf8") as fh:
        json.dump(verdict, fh, indent=1)
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
