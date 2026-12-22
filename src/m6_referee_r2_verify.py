"""Referee round 2: standalone verifier (standard library + numpy only, no project imports).

Check 1  m = 6 uniform certificates (lower side n >= 8, upper side n >= 7)
Check 2  exact counterexamples (first inequality at (6,6), (6,7); second at (7,7), (8,8), (8,9))
Check 3  k = 2 certificates for the second inequality, n = 3..28

Exit code 0 only if every check passes.  Raw results go to workspace/scratch/r2_results.json.

Conventions.  A word is a tuple of labels; the marked label 'k' is stored as -1.  For Hermitian
letters u^* is the reversed word.  mu is the shape (N - |mu|, mu) without its first row, where S_N
permutes the unmarked labels.  A tabloid is its tuple of lower rows (frozensets).
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import json
import sys
import time
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, lcm, log2, prod

import numpy as np

T0 = time.time()
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WS = os.path.join(ROOT, "workspace")
RES = {}


def rec(name, ok, **info):
    RES[name] = dict({"pass": bool(ok)}, **info)
    short = {a: b for a, b in info.items() if len(str(b)) < 140}
    print(f"[{time.time() - T0:6.1f}s] {'ok  ' if ok else 'FAIL'} {name} {short}", flush=True)
    return bool(ok)


def load(name):
    with open(os.path.join(WS, name), encoding="utf-8") as fh:
        return json.load(fh)


# ------------------------------------------------------------------ polynomials (lists, low to high)
def padd(a, b):
    if len(a) < len(b):
        a, b = b, a
    r = list(a)
    for i, c in enumerate(b):
        r[i] += c
    return r


def pmul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, c in enumerate(a):
        if c:
            for j, d in enumerate(b):
                r[i + j] += c * d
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


def div_linear(a, j):
    """a / (1 - j x) for an integer polynomial, or None if not divisible."""
    a = trim(a)
    if not a:
        return []
    q, carry = [], 0
    for c in a:
        carry = c + j * carry
        q.append(carry)
    return q[:-1] if q[-1] == 0 else None


def fall(x, k):
    return prod(x - i for i in range(k))


# ------------------------------------------------------------------ exact positivity
def ldl_pivots(M):
    """Exact Fraction LDL^T without pivoting; returns (pivots, L columns) or None if not PSD."""
    n = len(M)
    A = [[Fr(x) for x in row] for row in M]
    piv, cols = [], []
    for i in range(n):
        d = A[i][i]
        if d < 0 or (d == 0 and any(A[i][j] != 0 for j in range(i, n))):
            return None
        piv.append(d)
        col = [Fr(0)] * n
        col[i] = Fr(1)
        if d:
            for j in range(i + 1, n):
                if A[i][j]:
                    f = A[i][j] / d
                    col[j] = f
                    for t in range(j, n):
                        A[j][t] -= f * A[i][t]
                        A[t][j] = A[j][t]
        cols.append(col)
    return piv, cols


def is_pd(M):
    r = ldl_pivots(M)
    return r is not None and all(p > 0 for p in r[0])


def is_psd(M):
    return ldl_pivots(M) is not None


def dyadic_dd(C, tries=range(1, 41)):
    """Find dyadic invertible upper triangular T with T^t C T strictly diagonally dominant, checked
    in integers (this proves C > 0).  Returns the number of fractional bits of T (after a power-of-two scaling) or None."""
    n = len(C)
    den = lcm(*[Fr(x).denominator for r in C for x in r])
    Z = [[int(Fr(x) * den) for x in r] for r in C]
    if any(Z[i][i] <= 0 for i in range(n)):
        return None
    e = [round(log2(Z[i][i]) / 2) for i in range(n)]
    top = max(e)
    S = np.array([[Z[i][j] << (2 * top - e[i] - e[j]) for j in range(n)] for i in range(n)], dtype=object)
    f = np.array([[S[i, j] / (1 << 2 * top) for j in range(n)] for i in range(n)])
    try:
        T = np.linalg.inv(np.linalg.cholesky(f)).T
    except np.linalg.LinAlgError:
        return None
    T = T / np.max(np.abs(T), axis=0)
    for bits in tries:
        R = np.array([[int(round(x * 2.0 ** bits)) for x in r] for r in T], dtype=object)
        if any(R[i, i] == 0 for i in range(n)):
            continue
        G = R.T.dot(S).dot(R)
        if all(2 * G[i, i] > sum(abs(x) for x in G[i]) for i in range(n)):
            return bits
    return None


# ------------------------------------------------------------------ words
def canon(*ws):
    m, out = {}, []
    for w in ws:
        out.append(tuple(-1 if a == -1 else m.setdefault(a, len(m)) for a in w))
    return tuple(out)


@lru_cache(None)
def patterns(length, marked):
    """Set-partition patterns of a word; with marked=True letters may also be the marked label."""
    if length == 0:
        return ((),)
    out = []
    for w in patterns(length - 1, marked):
        top = max([a for a in w], default=-1)
        for a in ([-1] if marked else []) + list(range(max(top, -1) + 2)):
            out.append(w + (a,))
    return tuple(out)


def letters(w):
    return max([a for a in w], default=-1) + 1


# ------------------------------------------------------------------ Young symmetrizers
MUS = [(), (1,), (2,), (1, 1), (3,), (2, 1), (1, 1, 1)]


def mu_name(mu):
    return "".join(map(str, mu)) or "0"


def parity(p):
    return -1 if sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p))) % 2 else 1


@lru_cache(None)
def polytabloid(mu):
    """(support size L, dict tabloid -> sign) of e_T = sum_{q in C_T} sgn(q) qT, where T has the
    first row 0,1,.. on top of the columns and the lower rows filled consecutively."""
    width = mu[0] if mu else 0
    nxt, low = width, []
    for r in mu:
        low.append(list(range(nxt, nxt + r)))
        nxt += r
    cols = [[c] + [row[c] for row in low if c < len(row)] for c in range(width)]
    e = {}
    for qs in product(*[list(permutations(range(len(c)))) for c in cols]):
        g, sg = {}, 1
        for c, q in zip(cols, qs):
            sg *= parity(q)
            g.update({c[i]: c[q[i]] for i in range(len(c))})
        t = tuple(frozenset(g[x] for x in row) for row in low)
        e[t] = e.get(t, 0) + sg
    return nxt, e


@lru_cache(None)
def omega_c(mu, t, s):
    """sum over injections i of the labels U of (t, s) into {0..L-1} of e_T(i t) e_T(i s).
    The average over S_N of e_T(g t) e_T(g s) equals omega_c / (N)_|U|."""
    L, e = polytabloid(mu)
    U = sorted(frozenset().union(*t, *s)) if mu else []
    tot = 0
    for im in permutations(range(L), len(U)):
        m = dict(zip(U, im))
        a = e.get(tuple(frozenset(m[x] for x in r) for r in t), 0)
        if a:
            tot += a * e.get(tuple(frozenset(m[x] for x in r) for r in s), 0)
    return tot


def omega(mu, t, s):
    """(omega_c, |U|) with relabelling so that the cache is small."""
    m = {}
    for r in t + s:
        for x in sorted(r, key=lambda y: (y not in m, y)):
            m.setdefault(x, len(m))
    f = lambda tt: tuple(frozenset(m[x] for x in r) for r in tt)
    return omega_c(mu, f(t), f(s)), len(m)


def contents(mu, r):
    """Which letters of a word with r letters fill the lower rows (semistandard representatives)."""
    if mu == ():
        return [()]
    if len(mu) == 1:
        return [(frozenset(c),) for c in combinations(range(r), mu[0])]
    if mu == (2, 1):
        return [(frozenset((0, 1)), frozenset((2,))), (frozenset((0, 2)), frozenset((1,)))] if r == 3 else []
    return [tuple(frozenset((x,)) for x in c) for c in combinations(range(r), len(mu))]


def index_set(mu, marked):
    out = []
    for length in range(4):
        for w in patterns(length, marked):
            for S in contents(mu, letters(w)):
                out.append((w, S))
    return out


def hook_dim(shape):
    if any(shape[i] < shape[i + 1] for i in range(len(shape) - 1)):
        return 0
    conj = [sum(1 for r in shape if r > c) for c in range(shape[0])] if shape else []
    h = prod(shape[i] - c + conj[c] - i - 1 for i in range(len(shape)) for c in range(shape[i]))
    return factorial(sum(shape)) // h


def perm_character(rows, cyc):
    """Permutation character of S_n on tabloids with the given row sizes, at cycle type cyc."""
    if any(r < 0 for r in rows):
        return 0
    state = {tuple(rows): 1}
    for c in cyc:
        new = {}
        for st, v in state.items():
            for i in range(len(st)):
                if st[i] >= c:
                    t = st[:i] + (st[i] - c,) + st[i + 1:]
                    new[t] = new.get(t, 0) + v
        state = new
    return state.get(tuple([0] * len(rows)), 0)


def character(shape, cyc):
    l = len(shape)
    return sum(parity(p) * perm_character([shape[i] - i + p[i] for i in range(l)], cyc)
               for p in permutations(range(l)))


def int_partitions(n, m=None):
    m = m or n
    if n == 0:
        yield ()
    for a in range(min(n, m), 0, -1):
        for r in int_partitions(n - a, a):
            yield (a,) + r


def check_projectors():
    """P = (dim/|C_T|) * average of e_T e_T^t is idempotent and has the character of the irreducible
    representation, on the concrete tabloid modules of S_7, S_8, S_9."""
    ok, info = True, {}
    for N in (7, 8, 9):
        for mu in MUS:
            if not mu:
                continue
            j = sum(mu)
            tabs = []
            for c in permutations(range(N), j):
                p, rows = 0, []
                for r in mu:
                    rows.append(c[p:p + r])
                    p += r
                if all(list(r) == sorted(r) for r in rows):
                    tabs.append(tuple(frozenset(r) for r in rows))
            dim = hook_dim((N - j,) + mu)
            size = len(polytabloid(mu)[1])
            scale = factorial(N) // factorial(N - min(2 * j, N))
            A = np.array([[(lambda c, u: c * (scale // fall(N, u)))(*omega(mu, a, b)) for b in tabs]
                          for a in tabs], dtype=np.int64)
            # P = A * dim / (size * scale)
            idem = np.array_equal(A.dot(A) * dim, A * (size * scale))
            pos = {t: i for i, t in enumerate(tabs)}
            chars = True
            for cyc in int_partitions(N):
                s, st = {}, 0
                for c in cyc:
                    for i in range(c):
                        s[st + i] = st + (i + 1) % c
                    st += c
                img = [pos[tuple(frozenset(s[x] for x in r) for r in t)] for t in tabs]
                tr = Fr(int(sum(A[i, img[i]] for i in range(len(tabs)))) * dim, size * scale)
                chars &= tr == character((N - j,) + mu, cyc)
            ok &= idem and chars
            info[f"N{N}_{mu_name(mu)}"] = [len(tabs), dim]
    rec("C1.projectors_idempotent_with_irreducible_character", ok, N=[7, 8, 9],
        conjugacy_classes="all", tabloids_and_dims=info)


# ------------------------------------------------------------------ Check 1: certificate, identity
SC = 1 << 13          # common denominator of all kernel numerators
D_POLY = [1]
for _j in range(1, 6):
    D_POLY = pmul(D_POLY, [1, -_j])


def read_kernels(cert):
    K = {"A0": {}, "Ak": {}}
    clash = 0
    for ent in cert["kernel"]:
        f = lambda w: tuple(-1 if a == "k" else int(a) for a in w)
        u, v = f(ent["u"]), f(ent["v"])
        num = []
        for c in ent["num"]:
            z = Fr(c) * SC
            assert z.denominator == 1
            num.append(int(z))
        for key in {canon(u, v), canon(v, u)}:
            if key in K[ent["X"]] and trim(K[ent["X"]][key]) != trim(num):
                clash += 1
            K[ent["X"]][key] = num
    return K, clash


def all_orbits(marked):
    out = set()
    for a in range(4):
        for b in range(4):
            for w in patterns(a + b, marked):
                out.add(canon(w[:a], w[a:]))
    return out


def identity_residuals(K, sign, extra=None):
    """Coefficient of every word pattern of length <= 7 in RHS - (1 + sign * n^6/(n)_6 S_6), times
    SC * D(x).  RHS = sum K0(u,v) u^*(I - sum A_j) v + sum_k sum K1(u,v) u^* A_k v."""
    bad = cnt = 0
    for length in range(8):
        for w in patterns(length, False):
            cnt += 1
            tot = []
            for i in range(length + 1):
                u, v = w[:i][::-1], w[i:]
                if len(u) <= 3 and len(v) <= 3:
                    tot = padd(tot, K["A0"][canon(u, v)])
                if i < length and i <= 3 and length - i - 1 <= 3:
                    v = w[i + 1:]
                    tot = padd(tot, [-c for c in K["A0"][canon(u, v)]])
                    mk = lambda z: tuple(-1 if a == w[i] else a for a in z)
                    tot = padd(tot, K["Ak"][canon(mk(u), mk(v))])
            if length == 0:
                tot = padd(tot, [-SC * c for c in D_POLY])
            if length == 6 and len(set(w)) == 6:
                tot = padd(tot, [-sign * SC])
            bad += bool(trim(tot))
    return cnt, bad


# ------------------------------------------------------------------ Check 1: isotypic blocks
def block(Kx, mu, marked):
    """Integer polynomials B_pq(x), x = 1/n, with
        <F_p, K F_q> = n^(r_p + r_q - 2|mu|) B_pq(1/n) / (SC D(1/n)),
    F_p = Young symmetrizer applied to the word p.  Derivation: phi_p^t K phi_q is an S_N-map of the
    tabloid module, so on the multiplicity-one Specht module it is a scalar, its normalized trace
    against the projector omega.  One word w0 of pattern p is fixed; w' runs over joint patterns."""
    P = index_set(mu, marked)
    shift = 1 if marked else 0          # N = n - shift
    B = [[None] * len(P) for _ in P]
    for a, (w0, S0) in enumerate(P):
        r0 = letters(w0)
        for b, (w1, S1) in enumerate(P):
            tot = []
            r1 = letters(w1)

            def go(i, m, e):
                nonlocal tot
                if i == r1:
                    s = tuple(frozenset(m[x] for x in r) for r in S1)
                    c, U = omega(mu, S0, s)
                    if not c:
                        return
                    w = tuple(-1 if z == -1 else m[z] for z in w1)
                    low0, low1 = frozenset().union(*S0), frozenset().union(*s)
                    num = Kx(w0, w)
                    if not num:
                        return
                    t = [0] * ((r1 - e) - len(low0 & low1)) + [c * z for z in num]
                    for q in range(U, r0 + e):
                        t = pmul(t, [1, -(q + shift)])
                    tot = padd(tot, t)
                    return
                for lab in range(r0):
                    if lab not in m.values():
                        go(i + 1, {**m, i: lab}, e)
                go(i + 1, {**m, i: r0 + e}, e + 1)

            go(0, {}, 0)
            B[a][b] = trim(tot)
    return P, B


def shifted_coeffs(B, n0):
    """Cancel common factors (1 - j x); multiply by n^deg; expand in s = n - n0."""
    fac = []
    for j in range(1, 7):
        while True:
            Q = [[div_linear(e, j) for e in r] for r in B]
            if any(e is None for r in Q for e in r):
                break
            B = Q
            fac.append(j)
    deg = max(len(e) for r in B for e in r) - 1
    m = len(B)
    C = [[[0] * m for _ in range(m)] for _ in range(deg + 1)]
    pows = [[1]]
    for _ in range(deg):
        pows.append(pmul(pows[-1], [n0, 1]))
    for i in range(m):
        for j in range(m):
            t = []
            for d, c in enumerate(B[i][j]):
                if c:
                    t = padd(t, [c * z for z in pows[deg - d]])
            for d, c in enumerate(t):
                C[d][i][j] = c
    return fac, deg, C


def check_blocks(side, K, n0):
    """Returns dict of blocks.  All coefficient matrices in s must be positive definite."""
    keep = {}
    maxbits = 0
    for X, marked in (("A0", False), ("Ak", True)):
        tab = K[X]
        for mu in MUS:
            P, B = block(lambda u, v: tab[canon(u, v)], mu, marked)
            keep[X, mu] = (P, B)
            sym = all(B[i][j] == B[j][i] for i in range(len(P)) for j in range(i))
            info = {"size": len(P), "symmetric": sym}
            start = n0
            ok = sym
            if side == "U" and X == "Ak" and mu == ():
                # y_w = n^-|w| (A_i = I/n) must be in the kernel; F_p is the sum of all words of
                # pattern p, so y = sum_p n^-|p| F_p, i.e. coefficient n^(r_p - |p|) after scaling.
                zero = True
                for row in B:
                    t = []
                    for (w, _), e in zip(P, row):
                        t = padd(t, [0] * (len(w) - letters(w)) + e)
                    zero &= not trim(t)
                i0 = [i for i, (w, _) in enumerate(P) if w == ()][0]
                B = [[e for j, e in enumerate(r) if j != i0] for i, r in enumerate(B) if i != i0]
                pts = all(is_pd([[pval(e, Fr(1, n)) for e in r] for r in B]) for n in range(7, 29))
                info.update(kernel_vector_exact=zero, removed_word="empty (coefficient 1)",
                            exact_points_7_to_28_PD=pts, reduced_size=len(B))
                ok &= zero and pts
                start = 29
            fac, deg, C = shifted_coeffs(B, start)
            pd = [is_pd(c) for c in C]
            info["cancelled_form_PD"] = all(pd)
            power = 0
            while not all(pd) and power < 12:       # multiply by n = s + start > 0
                power += 1
                Z = [[0] * len(B) for _ in B]
                C = [[[start * a + b for a, b in zip(r, q)] for r, q in zip(c, prev)]
                     for c, prev in zip(C + [Z], [Z] + C)]
                pd = [is_pd(c) for c in C]
            bits = [dyadic_dd(c) if p else None for c, p in zip(C, pd)]
            dd = all(b is not None for b in bits)
            if dd:
                maxbits = max([maxbits] + bits)
            info.update(s_equals=f"n-{start}", degree=deg + power, multiplier=f"n^{power}", cancelled=[f"1-{j}/n" for j in fac],
                        coefficient_matrices=len(C), all_PD=all(pd), dyadic_diagonal_dominance=dd,
                        dyadic_bits=max(bits) if dd else None)
            rec(f"C1.{side}.block.{X}_{mu_name(mu)}", ok and all(pd) and dd, **info)
    # D(1/n) and the cancelled factors 1 - j/n, j <= 6, are positive for n >= n0 >= 7
    rec(f"C1.{side}.cancelled_factors_positive", all(n0 - j > 0 for j in range(1, 7)), n0=n0)
    return keep, maxbits


def check_completeness():
    """Number of basis maps times dimension = number of words, and the Gram matrices are PD."""
    ok = True
    sizes = {}
    for X, marked in (("A0", False), ("Ak", True)):
        mult = {mu: len(index_set(mu, marked)) for mu in MUS}
        sizes[X] = [mult[mu] for mu in MUS]
        for N in range(6, 14):          # polynomials of degree 3 in N: 8 points prove the identity
            M = N + (1 if marked else 0)
            ok &= sum(mult[mu] * hook_dim((N - sum(mu),) + mu) for mu in MUS) == 1 + M + M ** 2 + M ** 3
        for mu in MUS:                  # K = identity gives the Gram matrix of the F_p
            P, G = block(lambda u, v: [1] if u == v else [], mu, marked)
            for i, (w, _) in enumerate(P):
                for j, (z, _) in enumerate(P):
                    if w != z:
                        ok &= not G[i][j]
            # Gram block of one word pattern: constant matrix times common falling factor
            for w in {p[0] for p in P}:
                ix = [i for i, p in enumerate(P) if p[0] == w]
                sub = [[G[i][j] for j in ix] for i in ix]
                c = shifted_coeffs(sub, 6 + (1 if marked else 0))[2]
                # positive definite at the start point, positive semidefinite coefficients after
                ok &= is_pd(c[0]) and all(is_psd(z) for z in c)
    rec("C1.isotypic_completeness", ok, multiplicities=sizes, shapes=[mu_name(m) for m in MUS],
        valid_from="N=6 (K0: n>=6, K1: n>=7)")


# ------------------------------------------------------------------ concrete kernels on all words
def words_upto(n, length=3):
    return [w for l in range(length + 1) for w in product(range(n), repeat=l)]


def kernel_matrix(rows, cols, mark, value, dtype=object):
    """Matrix value(canon(u, v)) for u in rows, v in cols; label `mark` is the marked one."""
    def enc(ws):
        return np.array([list(w) + [-9] * (3 - len(w)) for w in ws]).reshape(len(ws), 3)
    a, b = enc(rows), enc(cols)
    code = np.zeros((len(rows), len(cols)), dtype=np.int64)
    ca, cb = np.zeros(len(rows), dtype=np.int64), np.zeros(len(cols), dtype=np.int64)
    for arr, c in ((a, ca), (b, cb)):
        for i in range(3):
            c *= 3
            c += np.where(arr[:, i] == -9, 0, np.where(arr[:, i] == mark, 1, 2))
            for j in range(i):
                c *= 2
                c += arr[:, i] == arr[:, j]
    code += ca[:, None]
    code = code * (int(cb.max()) + 1) + cb[None, :]
    for i in range(3):
        for j in range(3):
            code = 2 * code + (a[:, i][:, None] == b[:, j][None, :])
    uq, first, inv = np.unique(code.ravel(), return_index=True, return_inverse=True)
    f = lambda w: tuple(-1 if z == mark else z for z in w)
    vals = np.empty(len(uq), dtype=dtype)
    for t, p in enumerate(first):
        vals[t] = value(canon(f(rows[p // len(cols)]), f(cols[p % len(cols)])))
    return vals[inv.ravel()].reshape(len(rows), len(cols))


def check_symmetrizer_concrete(side, K, keep, n):
    """Compare the symbolic block with F_p^t K F_q for explicit vectors on all words at this n."""
    ok = True
    W = words_upto(n)
    pos = {w: i for i, w in enumerate(W)}
    for X, marked in (("A0", False), ("Ak", True)):
        mark = n - 1 if marked else None
        N = n - 1 if marked else n
        val = lambda key: int(pval(K[X][key], Fr(1, n)) * n ** 10)
        M = kernel_matrix(W, W, mark, val)
        ok &= bool(np.array_equal(M, M.T))
        for mu in MUS:
            P, B = keep[X, mu]
            j = sum(mu)
            F = []
            for w, S in P:
                r = letters(w)
                vec = {}
                for t, sg in polytabloid(mu)[1].items():
                    used = frozenset().union(*t) if mu else frozenset()
                    slots = [sorted(s) for s in S]
                    low = [z for s in slots for z in s]
                    rest = [z for z in range(r) if z not in low]
                    for fill in product(*[permutations(sorted(row)) for row in t]):
                        m0 = {z: y for s, f in zip(slots, fill) for z, y in zip(s, f)}
                        for o in permutations([y for y in range(N) if y not in used], len(rest)):
                            m = {**m0, **dict(zip(rest, o))}
                            i = pos[tuple(mark if z == -1 else m[z] for z in w)]
                            vec[i] = vec.get(i, 0) + sg
                F.append((np.array(list(vec)), np.array(list(vec.values()), dtype=object)))
            KF = np.stack([M[:, ix].dot(cf) for ix, cf in F], axis=1)
            for a, (ix, cf) in enumerate(F):
                row = cf.dot(KF[ix])
                for b in range(len(P)):
                    e = letters(P[a][0]) + letters(P[b][0]) - 2 * j
                    ok &= row[b] == n ** e * pval(B[a][b], Fr(1, n)) * n ** 10
    rec(f"C1.{side}.blocks_match_concrete_S_n.n{n}", ok, words=len(W))


def check_fixed_vectors(side, K, n):
    """Second proof of K >= 0 at this n, without Specht modules.  H = S_{N-3} fixes labels 0,1,2.
    Words of length <= 3 form a sum of submodules of the module of injections {0,1,2} -> [N], which
    is Ind_H^G 1.  By Frobenius reciprocity each constituent has a nonzero H-fixed vector, so an
    invariant K is PSD iff its compression to the H-fixed vectors (orbit sums) is PSD."""
    W = words_upto(n)
    out = []
    ok = True
    for X, marked in (("A0", False), ("Ak", True)):
        mark = n - 1 if marked else None
        orb = {}
        for i, w in enumerate(W):
            m = {}
            key = tuple(z if z < 3 or z == mark else ("f", m.setdefault(z, len(m))) for z in w)
            orb.setdefault(key, []).append(i)
        keys = list(orb)
        val = lambda key: int(pval(K[X][key], Fr(1, n)) * n ** 10)
        M = kernel_matrix([W[orb[k][0]] for k in keys], W, mark, val)
        A = np.stack([M[:, orb[k]].sum(axis=1) for k in keys], axis=1)
        A = A * np.array([len(orb[k]) for k in keys], dtype=object)[:, None]
        ok &= bool(np.array_equal(A, A.T))
        null = 0
        if side == "U" and X == "Ak":
            y = np.array([n ** (3 - len(k)) for k in keys], dtype=object)
            ok &= all(z == 0 for z in A.dot(y))
            i0 = keys.index(())
            A = np.delete(np.delete(A, i0, 0), i0, 1)
            null = 1
        ok &= dyadic_dd(A, (24, 32, 40, 48)) is not None
        out.append([X, len(keys), null])
    rec(f"C1.{side}.fixed_vector_criterion.n{n}", ok, kernel_size_nullity=out)


def random_tuple(rng, n, d, tight):
    A = []
    for _ in range(n):
        r = int(rng.integers(1, d + 1))
        G = rng.normal(size=(d, r)) + 1j * rng.normal(size=(d, r))
        A.append(G @ G.conj().T * rng.uniform(0.2, 2))
    A = np.array(A)
    top = np.linalg.eigvalsh(A.sum(0))[-1]
    return A / (top * (1 if tight else 1.3))


def word_products(A, W):
    d = A.shape[1]
    V = np.zeros((len(W), d, d), dtype=complex)
    pos = {w: i for i, w in enumerate(W)}
    for i, w in enumerate(W):
        V[i] = np.eye(d) if not w else V[pos[w[:-1]]] @ A[w[-1]]
    return V


def sandwich(M, V, X):
    """sum_{u,v} M(u,v) V_u^* X V_v."""
    d = V.shape[1]
    Y = (M @ V.reshape(len(V), -1)).reshape(-1, d, d)
    return np.einsum("uba,bc,ucd->ad", V.conj(), X, Y, optimize=True)


def check_random(side, K, n):
    rng = np.random.default_rng(1000 * n + (side == "U"))
    sign = 1 if side == "L" else -1
    W = words_upto(n)
    pos = {w: i for i, w in enumerate(W)}
    Dn = pval(D_POLY, Fr(1, n)) * SC
    val = lambda X: (lambda key: float(pval(K[X][key], Fr(1, n)) / Dn))
    K0 = kernel_matrix(W, W, None, val("A0"), float)
    K1 = kernel_matrix(W, W, n - 1, val("Ak"), float)
    tup = np.array(list(permutations(range(n), 6)))
    err = herm = 0.0
    low = 1.0
    for d in (2, 3, 4):
        for tight in (True, False):
            A = random_tuple(rng, n, d, tight)
            S = np.zeros((d, d), dtype=complex)
            for ch in np.array_split(tup, max(1, len(tup) // 20000)):
                Q = A[ch[:, 0]]
                for i in range(1, 6):
                    Q = Q @ A[ch[:, i]]
                S += Q.sum(0)
            Wm = S * n ** 6 / fall(n, 6)
            herm = max(herm, np.abs(Wm - Wm.conj().T).max())
            V = word_products(A, W)
            parts = [sandwich(K0, V, np.eye(d) - A.sum(0))]
            for k in range(n):
                sw = {k: n - 1, n - 1: k}
                ix = [pos[tuple(sw.get(z, z) for z in w)] for w in W]
                # K1 for the mark k: value at (w, w') is K1(swap w, swap w')
                parts.append(sandwich(K1, V[ix], A[k]))
            err = max(err, np.abs(sum(parts) - np.eye(d) - sign * Wm).max())
            low = min(low, min(np.linalg.eigvalsh((p + p.conj().T) / 2)[0] for p in parts))
    rec(f"C1.{side}.random_complex_matrices.n{n}", err < 1e-12 and low > -1e-12 and herm < 1e-12,
        d=[2, 3, 4], max_error=float(err), min_eig_of_any_SOS_term=float(low),
        hermitian_defect=float(herm))


def check_bridge(K):
    """Exact free-algebra check of  sum K(u,v) u^* X v = sum_r c_r h_r^* X h_r,  h_r = sum_v L_vr v,
    on a principal submatrix of K0 (n = 8), with c_r > 0 from the exact LDL^T."""
    W = words_upto(3, 2)
    n = 8
    M = [[pval(K["A0"][canon(u, v)], Fr(1, n)) for v in W] for u in W]
    piv, cols = ldl_pivots(M)
    lhs, rhs = {}, {}
    for i, u in enumerate(W):
        for j, v in enumerate(W):
            key = u[::-1] + ("X",) + v
            lhs[key] = lhs.get(key, 0) + M[i][j]
    for c, h in zip(piv, cols):
        for i, u in enumerate(W):
            for j, v in enumerate(W):
                key = u[::-1] + ("X",) + v
                rhs[key] = rhs.get(key, 0) + c * h[i] * h[j]
    rec("C1.bridge_gram_factorization_exact", lhs == rhs and all(c > 0 for c in piv),
        words=len(W), monomials=len(lhs))


def check1(sides):
    if "L" in sides:
        check_projectors()
        check_completeness()
    for side, n0, sign in (("L", 8, 1), ("U", 7, -1)):
        if side not in sides:
            continue
        cert = load(f"m6_uniform_cert_{side}.json")
        K, clash = read_kernels(cert)
        full = all(set(K[X]) == all_orbits(X == "Ak") for X in K)
        den = cert["denominator"] == "prod_j (1-j x)^e_j" and cert["e"] == [0, 1, 1, 1, 1, 1]
        rec(f"C1.{side}.schema", full and den and clash == 0 and cert["n0"] == n0 and cert["m"] == 6,
            orbits=[len(K["A0"]), len(K["Ak"])], clashes=clash)
        cnt, bad = identity_residuals(K, sign)
        rec(f"C1.{side}.symbolic_identity", cnt == 1156 and bad == 0, patterns=cnt, nonzero=bad)
        if side == "L":
            check_bridge(K)
        keep, bits = check_blocks(side, K, n0)
        rec(f"C1.{side}.dyadic_bits_max", True, bits=bits)
        for n in ((8, 9) if side == "L" else (7, 8)):
            check_symmetrizer_concrete(side, K, keep, n)
        for n in range(n0, 14):
            check_fixed_vectors(side, K, n)
        for n in ((8, 9, 10) if side == "L" else (7, 8, 9, 10)):
            check_random(side, K, n)
        # negative controls
        n = n0 - 1
        ind = []
        for (X, mu), (P, B) in keep.items():
            if n - (X == "Ak") >= sum(mu) + (mu[0] if mu else 0):
                if not is_psd([[pval(e, Fr(1, n)) for e in r] for r in B]):
                    ind.append(f"{X}_{mu_name(mu)}")
        rec(f"NC.{side}.kernel_not_PSD_at_n{n}", bool(ind), indefinite=ind)
        T = {X: dict(K[X]) for X in K}
        key = canon((0, 1), (2, -1))
        T["Ak"][key] = padd(T["Ak"][key], [1])
        rec(f"NC.{side}.tampered_entry_rejected", identity_residuals(T, sign)[1] > 0)
        rec(f"NC.{side}.wrong_sign_rejected", identity_residuals(K, -sign)[1] > 0)


# ------------------------------------------------------------------ Check 2
def real_form(re, im):
    d = len(re)
    return [[(re if (i < d) == (j < d) else im)[i % d][j % d] * (-1 if i < d <= j else 1)
             for j in range(2 * d)] for i in range(2 * d)]


def brute_product_sum(A, k):
    """Sum of A_i1 ... A_ik over all injective k-tuples, tuple by tuple (integers, object dtype)."""
    A = [np.array(a, dtype=object) for a in A]
    tot = np.zeros_like(A[0])
    count = 0
    stack = [((i,), A[i]) for i in range(len(A))]
    while stack:
        t, Q = stack.pop()
        if len(t) == k:
            tot = tot + Q
            count += 1
            continue
        stack += [(t + (j,), Q.dot(A[j])) for j in range(len(A)) if j not in t]
    return tot, count


def check_octahedra():
    I2 = [[1, 0], [0, 1]]
    Z2 = [[0, 0], [0, 0]]
    pauli = [([[0, 1], [1, 0]], Z2), (Z2, [[0, -1], [1, 0]]), ([[1, 0], [0, -1]], Z2)]
    A = []
    for re, im in pauli:
        for s in (1, -1):
            A.append(real_form([[I2[i][j] + s * re[i][j] for j in range(2)] for i in range(2)],
                               [[s * im[i][j] for j in range(2)] for i in range(2)]))
    tot, cnt = brute_product_sum(A, 6)
    W = [[Fr(int(x), 720) for x in r] for r in tot]
    ok = all(is_psd(a) for a in A) and cnt == 720
    ok &= all(sum(a[i][j] for a in A) == 6 * (i == j) for i in range(4) for j in range(4))
    ok &= all(W[i][j] == (Fr(-16, 15) if i == j else 0) for i in range(4) for j in range(4))
    rec("C2.m6.n6.lower.bloch_octahedron_2x2", ok, tuples=cnt, W=str(W[0][0]) + " I")
    # spin 1: A = (3/2)(S^2 +- S), S_c has entries -i eps_{cab}; stored as 2A
    eps = lambda a, b, c: (a - b) * (b - c) * (c - a) // 2
    A = []
    for c in range(3):
        for s in (1, -1):
            A.append(real_form([[3 * (a == b != c) for b in range(3)] for a in range(3)],
                               [[-3 * s * eps(c, a, b) for b in range(3)] for a in range(3)]))
    tot, cnt = brute_product_sum(A, 6)
    W = [[Fr(int(x), 720 * 64) for x in r] for r in tot]
    ok = all(is_psd(a) for a in A) and cnt == 720
    ok &= all(sum(a[i][j] for a in A) == 12 * (i == j) for i in range(6) for j in range(6))
    ok &= all(W[i][j] == (Fr(81, 80) if i == j else 0) for i in range(6) for j in range(6))
    rec("C2.m6.n6.upper.spin1_octahedron_3x3", ok, tuples=cnt, W=str(W[0][0]) + " I")


def check_desa(n, q, want):
    raw = load(f"m6_witness_n{n}_rational.json")["matrices"]
    A = [[[Fr(x) for x in r] for r in a] for a in raw]
    # own construction: A_j = I + q (1 f^t + f 1^t), f = e_j - 1/n
    own = [[[Fr(a == b) + q * (Fr(b == j) - Fr(1, n) + Fr(a == j) - Fr(1, n)) for b in range(n)]
            for a in range(n)] for j in range(n)]
    den = lcm(*[x.denominator for a in A for r in a for x in r])
    tot, cnt = brute_product_sum([[[int(x * den) for x in r] for r in a] for a in A], 6)
    W = [[Fr(int(x), cnt * den ** 6) for x in r] for r in tot]
    eig = {sum(r) for r in W}
    ok = A == own and all(is_psd(a) for a in A) and eig == {want} and want < -1
    ok &= all(sum(a[i][j] for a in A) == n * (i == j) for i in range(n) for j in range(n))
    ok &= all(W[i][j] == W[j][i] for i in range(n) for j in range(n)) and cnt == fall(n, 6)
    rec(f"C2.m6.n{n}.lower.rational", ok, q=str(q), tuples=cnt, W_on_ones=str(want))


def alpha_beta(M):
    """(alpha, beta) with M = alpha I + beta J exactly, or None."""
    n = len(M)
    b = M[0][1]
    a = M[0][0] - b
    return (a, b) if all(M[i][j] == a * (i == j) + b for i in range(n) for j in range(n)) else None


def check_second_inequality(k, n):
    w = load(f"wv_witness_{k}_{n}_rational.json")
    g, q, den = Fr(w["g"]), Fr(w["q"]), w["denominator"]
    Z = [np.array(m, dtype=object) for m in w["integer_matrices"]]
    own = True
    for j in range(n):
        for a in range(n):
            for b in range(n):
                fa, fb = Fr(a == j) - Fr(1, n), Fr(b == j) - Fr(1, n)
                v = Fr(a == b) + (g - 1) * (Fr(1, n) + Fr(n, n - 1) * fa * fb) + q * (fa + fb)
                own &= v * den == Z[j][a, b]
    psd = all(is_psd(m.tolist()) for m in Z)
    unital = alpha_beta([[Fr(int(x)) for x in r] for r in sum(Z)]) is not None and sum(Z)[0, 1] == 0
    # (b) full matrix E_wr = Phi^k(I) / n^k, Phi(X) = sum B X B
    X = np.array([[int(a == b) for b in range(n)] for a in range(n)], dtype=object)
    for _ in range(k):
        X = sum(b.dot(X).dot(b) for b in Z)
    wr = alpha_beta([[Fr(int(x), den ** (2 * k) * n ** k) for x in r] for r in X])
    lam = max(wr[0], wr[0] + n * wr[1]) if wr else None
    # (d) without replacement: full matrix by a recursion over set sizes.  B_s(j) = P_s B_j P_s^t is
    # checked, so X_S for |S| = m is a relabelling of X_{0..m-1}.
    cov = all(Z[s[j]][s[a], s[b]] == Z[j][a, b]
              for s in ([1, 0] + list(range(2, n)), list(range(1, n)) + [0])
              for j in range(n) for a in range(n) for b in range(n))
    Xm = np.array([[int(a == b) for b in range(n)] for a in range(n)], dtype=object)
    for m in range(1, k + 1):
        new = 0
        for b in range(m):
            s = [i for i in range(m) if i != b] + [b] + list(range(m, n))   # s maps 0..m-2 to S\b
            inv = [s.index(i) for i in range(n)]
            new = new + Z[b].dot(Xm[np.ix_(inv, inv)]).dot(Z[b])
        Xm = new
    tot = 0
    for S in combinations(range(n), k):
        s = list(S) + [i for i in range(n) if i not in S]
        inv = [s.index(i) for i in range(n)]
        tot = tot + Xm[np.ix_(inv, inv)]
    wo = alpha_beta([[Fr(int(x), den ** (2 * k) * fall(n, k)) for x in r] for r in tot])
    quot = wo[0] + n * wo[1] if wo else None
    # brute force over every injective k-tuple: 1^t E_wo 1 = average of |A_i1 ... A_ik 1|^2
    total, count = 0, 0
    for first in range(n):
        level = [((1 << first), Z[first].dot(np.ones(n, dtype=object))[None, :])]
        for _ in range(k - 1):
            nxt = {}
            for mask, V in level:
                for b in range(n):
                    if not mask >> b & 1:
                        nxt.setdefault(mask | 1 << b, []).append(V.dot(Z[b]))
            level = [(m, np.concatenate(v)) for m, v in nxt.items()]
        for _, V in level:
            total += int((V * V).sum())
            count += len(V)
    brute = Fr(total, n * count * den ** (2 * k))
    ok = own and psd and cov and wr is not None and wo is not None and count == fall(n, k)
    ok &= brute == quot and quot > lam
    ok &= Fr(w["norm_Ewr"]) == lam and Fr(w["quotient_Ewo"]) == quot
    rec(f"C2.second.{k}_{n}", ok, psd=psd, unital=unital, tuples_brute_force=count,
        E_wr_is_alpha_I_plus_beta_J=wr is not None,
        alpha_on_ones_perp=str(wr[0]), alpha_plus_n_beta_on_ones=str(wr[0] + n * wr[1]),
        float_perp=float(wr[0]), float_ones=float(wr[0] + n * wr[1]),
        lambda_max_attained_on="ones" if wr[1] > 0 else "ones_perp",
        E_wo_quotient=str(quot), E_wo_quotient_float=float(quot),
        E_wo_full_spectrum=[float(wo[0]), float(quot)], brute_equals_recursion=brute == quot,
        ratio=float(quot / lam), exact_gap=str(quot - lam))


def check2():
    check_octahedra()
    check_desa(6, Fr(4, 9), Fr(-736255, 531441))
    check_desa(7, Fr(2, 5), Fr(-15939, 15625))
    for k, n in ((7, 7), (8, 8), (8, 9)):
        check_second_inequality(k, n)


# ------------------------------------------------------------------ Check 3
def read_wv(n):
    c = load(f"wv_k2_cert_n{n}.json")
    out = []
    for b in c["blocks"]:
        mu = tuple(int(z) for z in b["name"].split("_")[1] if z != "0")
        f = lambda w: tuple(-1 if a == "k" else int(a) for a in w)
        basis = [(f(w), tuple(frozenset(r) for r in S)) for w, S in b["basis"]]
        out.append((b["name"], b["X"], mu, basis, [[Fr(x) for x in r] for r in b["gram"]]))
    return c, out


def wv_kernels(n, blocks, weighted=True):
    """Averaged kernels K_X(u, v) = sum_pq G_pq E_g[F_p(g u) F_q(g v)] / |C_T| for X = 1, Ak, n^2-T.
    The files do not state the factor 1/|C_T| (order of the column group).  It is positive, so it
    does not affect the SOS argument; the exact identity below holds with it and fails without it."""
    by = {}
    for name, X, mu, basis, G in blocks:
        N = n - 1 if X == "Ak" else n
        for p, (w, S) in enumerate(basis):
            by.setdefault((X, w), []).append((name, mu, p, S, basis, G, N))
    cache = {}

    def value(X, u, v):
        key = (X, u, v)
        if key not in cache:
            tot = Fr(0)
            ms = {}
            for z in v:
                if z != -1:
                    ms.setdefault(z, len(ms))
            v0 = tuple(-1 if z == -1 else ms[z] for z in v)
            back = {b: a for a, b in ms.items()}
            for name, mu, p, S, basis, G, N in by.get((X, u), []):
                for q, (w, R) in enumerate(basis):
                    if w == v0 and G[p][q]:
                        c, U = omega(mu, S, tuple(frozenset(back[z] for z in r) for r in R))
                        if c:
                            tot += G[p][q] * c / (fall(N, U) * (len(polytabloid(mu)[1]) if weighted else 1))
            cache[key] = tot
        return cache[key]
    return value


def wv_residuals(n, value, ak_scale):
    """Nonzero coefficients of RHS - (n(n-1) - sum_{a != b} A_b A_a^2 A_b), all word orbits."""
    bad = cnt = 0
    for length in range(7):
        for w in patterns(length, False):
            if letters(w) > n:
                continue
            cnt += 1
            t = Fr(0)
            for i in range(length + 1):
                u = w[:i][::-1]
                if i <= 3 and length - i <= 3:
                    t += value("1", *canon(u, w[i:]))
                if i <= 1 and length - i <= 1:
                    t += n * n * value("n^2-T", *canon(u, w[i:]))
                if i <= 2 and i < length and length - i - 1 <= 2:
                    mk = lambda z: tuple(-1 if a == w[i] else a for a in z)
                    t += ak_scale * value("Ak", *canon(mk(u), mk(w[i + 1:])))
                if i <= 1 and 0 <= length - i - 4 <= 1:
                    b, a, c, e = w[i:i + 4]
                    if b == e and a == c:
                        t -= value("n^2-T", *canon(u, w[i + 4:]))
            if length == 0:
                t -= n * (n - 1)
            if length == 4 and w == (0, 1, 1, 0):
                t += 1
            bad += t != 0
    return cnt, bad


def check3():
    summary = {}
    allok = True
    words3 = lambda n, l: words_upto(n, l)
    for n in range(3, 29):
        c, blocks = read_wv(n)
        value = wv_kernels(n, blocks)
        ok = c["n"] == n and c["k"] == 2 and all(X in ("1", "Ak", "n^2-T") for _, X, _, _, _ in blocks)
        # the Ak part is averaged over S_n: (1/n) sum_k h_k^* A_k h_k.  A sum over k (factor 1) is
        # also a valid certificate shape; the residual decides which one the file means.
        r = {str(s): wv_residuals(n, value, s) for s in (Fr(1, n), Fr(1))}
        good = [s for s, (cnt, bad) in r.items() if bad == 0]
        ok &= len(good) == 1
        mins = []
        for name, X, mu, basis, G in blocks:
            sym = all(G[i][j] == G[j][i] for i in range(len(G)) for j in range(i))
            words_ok = all(len(w) <= {"1": 3, "Ak": 2, "n^2-T": 1}[X] for w, _ in basis)
            H = G
            if name in c["kernel"]:
                y = [Fr(z) for z in c["kernel"][name]]
                ok &= y[0] != 0 and all(sum(a * b for a, b in zip(row, y)) == 0 for row in G)
                H = [row[1:] for row in G[1:]]
            piv = ldl_pivots(H)
            pd = piv is not None and all(p > 0 for p in piv[0])
            ok &= sym and words_ok and pd and len(G) == len(basis)
            mins.append(pd)
        summary[n] = {"pass": bool(ok), "word_orbits": r[str(Fr(1, n))][0],
                      "residuals": r[good[0]][1] if good else [z[1] for z in r.values()],
                      "Ak_weight": good, "blocks_PD_after_pinning": f"{sum(mins)}/{len(mins)}",
                      "pinned": sorted(c["kernel"])}
        allok &= bool(ok)
        if n == 10:
            raw = [wv_residuals(n, wv_kernels(n, blocks, False), s)[1] for s in (Fr(1, n), Fr(1))]
            rec("C3.k2.files_omit_the_block_weights", min(raw) > 0, nonzero_without_weights=raw,
                weights={b[0]: str(Fr(1, len(polytabloid(b[2])[1]))) for b in blocks})
            bad = [list(b) for b in blocks]
            G = [list(z) for z in bad[0][4]]
            G[1][1] += Fr(1, 10 ** 9)
            bad[0][4] = G
            rec("NC.k2.tampered_gram_rejected", wv_residuals(n, wv_kernels(n, bad), Fr(1, n))[1] > 0)
        if n <= 6:
            W3, W2, W1 = words3(n, 3), words3(n, 2), words3(n, 1)
            f = lambda X: (lambda key: float(value(X, *key)))
            KS = kernel_matrix(W3, W3, None, f("1"), float)
            KA = kernel_matrix(W2, W2, n - 1, f("Ak"), float)
            KT = kernel_matrix(W1, W1, None, f("n^2-T"), float)
            pos = {w: i for i, w in enumerate(W2)}
            rng = np.random.default_rng(n)
            err, low = 0.0, 1.0
            for trial in range(4):
                A = random_tuple(rng, n, 3, True)
                P2 = sum(a @ a for a in A)
                T = sum(a @ P2 @ a for a in A)
                sc = (n * n / np.linalg.eigvalsh(T)[-1]) ** 0.25 * (1 if trial < 2 else 0.8)
                A = A * sc
                T = T * sc ** 4
                Q = sum(a @ a @ a @ a for a in A)
                parts = [sandwich(KS, word_products(A, W3), np.eye(3)),
                         sandwich(KT, word_products(A, W1), n * n * np.eye(3) - T)]
                V = word_products(A, W2)
                for k in range(n):
                    sw = {k: n - 1, n - 1: k}
                    ix = [pos[tuple(sw.get(z, z) for z in w)] for w in W2]
                    parts.append(sandwich(KA, V[ix], A[k]) / n)
                err = max(err, np.abs(sum(parts) - (n * (n - 1) * np.eye(3) - (T - Q))).max())
                low = min(low, min(np.linalg.eigvalsh((p + p.conj().T) / 2)[0] for p in parts))
            rec(f"C3.k2.random_complex_3x3.n{n}", err < 1e-12 and low > -1e-12, max_error=float(err),
                min_eig_of_any_SOS_term=float(low), scale=n * n)
    rec("C3.k2.certificates_n3_to_28", allok and len(summary) == 26, verified=sum(
        s["pass"] for s in summary.values()), per_n=summary)


def main():
    """No argument: everything.  Arguments from {L, U, 2, 3}: only those parts (independent)."""
    parts = sys.argv[1:] or ["L", "U", "2", "3"]
    check1([p for p in parts if p in "LU"])
    if "2" in parts:
        check2()
    if "3" in parts:
        check3()
    failed = [k for k, v in RES.items() if not v["pass"]]
    out = {"checks": len(RES), "failed": failed, "seconds": round(time.time() - T0, 1), "results": RES}
    with open(os.path.join(WS, "scratch", "r2_results" + "".join("_" + p for p in sys.argv[1:]) + ".json"),
              "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=1)
    print(f"checks {len(RES)}  failed {failed}  {out['seconds']} s", flush=True)
    return 0 if not failed else 1


if __name__ == "__main__":
    sys.exit(main())
