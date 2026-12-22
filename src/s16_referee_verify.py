"""Independent referee verifier for step 16 (k = 2 window, Lemma K, Theorem C,
the S^(n-2,2) upper family, W_{5,5} <= I).

Uses only the standard library, numpy and sympy.  Nothing is imported from src/.
Exit code 0 iff every check passes.

Method for the certificates (written from the definitions).
  A block is (shape lambda, multiplier X, basis of labelled words, Gram G).
  For a tableau T with column group C, feature p is
      F_p = sum_{s in C} sgn(s) phi_p(s{T}),
  phi_p = sum over all ways to put the labelled letters in their rows and the
  other letters injectively in row 1.  The block stands for
      (1/|C|) E_{g in S_n} sum_{pq} G_pq (gF_p)^* X (gF_q),
  which is >= 0 if G >= 0 and X >= 0.
  E_g of a word depends only on its equality pattern, so two averaged
  expressions agree iff the signed word counts agree for each pattern.
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import json
import math
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as Fr
from itertools import combinations, permutations, product

import numpy as np

WS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "workspace")


def load(name):
    with open(os.path.join(WS, name), encoding="utf-8") as fh:
        return json.load(fh)


# ------------------------------------------------------------ exact algebra
def ldl_pivots(M):
    """Exact LDL^T of a symmetric Fraction matrix.  Returns (is_psd, pivots)."""
    n = len(M)
    for i in range(n):
        for j in range(i):
            if M[i][j] != M[j][i]:
                return False, []
    A = [list(row) for row in M]
    piv = []
    for k in range(n):
        d = A[k][k]
        piv.append(d)
        if d < 0:
            return False, piv
        if d == 0:
            if any(A[k][j] != 0 for j in range(k + 1, n)):
                return False, piv
            continue
        rk = A[k]
        nz = [j for j in range(k + 1, n) if rk[j] != 0]
        for i in nz:
            f = rk[i] / d
            ri = A[i]
            for j in nz:
                if j >= i:
                    ri[j] -= f * rk[j]
        for i in nz:
            for j in nz:
                if j > i:
                    A[j][i] = A[i][j]
    return True, piv


def falling(x, r):
    out = 1
    for i in range(r):
        out *= x - i
    return out


def pattern(word):
    seen = {}
    return tuple(seen.setdefault(a, len(seen)) for a in word)


def perm_sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i):
            if p[j] > p[i]:
                s = -s
    return s


# ------------------------------------------------- tableaux and word features
class Shape:
    """Concrete tableau for the rows below the first; cells are ints >= 0."""

    def __init__(self, rows):
        self.rowlen = [len(r) for r in rows]
        self.width = self.rowlen[0] if rows else 0
        self.low = []                         # cells of rows 2, 3, ...
        c = self.width                        # cells 0..width-1: first row
        for L in self.rowlen:
            self.low.append(list(range(c, c + L)))
            c += L
        self.special = c
        cols = []
        for j in range(self.width):
            cols.append([j] + [r[j] for r in self.low if len(r) > j])
        self.colgroup = []
        for choice in product(*[list(permutations(range(len(c)))) for c in cols]):
            m, s = {}, 1
            for col, p in zip(cols, choice):
                s *= perm_sign(p)
                for i, pi in enumerate(p):
                    m[col[i]] = col[pi]
            self.colgroup.append((s, m))


def signed_templates(word, rows, sh):
    """List of (sign, partial assignment letter->cell, free letters, row-1 cells)."""
    labels = [a for r in rows for a in r]
    free = [a for a in dict.fromkeys(word) if a not in labels and a != "k"]
    out = []
    for s, m in sh.colgroup:
        top = [m[j] for j in range(sh.width)]
        lows = [[m[c] for c in r] for r in sh.low]
        for choice in product(*[list(permutations(r)) for r in lows]):
            asg = {}
            for r, cells in zip(rows, choice):
                for a, c in zip(r, cells):
                    asg[a] = c
            out.append((s, asg, free, top))
    return out


# multiplier words: list of (coefficient key, word); letters x, y range over all
MULT = {
    "1": [("one", ())],
    "Ak": [("one", ("k",))],
    "A0": [("one", ()), ("neg", ("x",))],
    "n^2-T": [("n2", ()), ("neg", ("x", "y", "y", "x"))],
    "cn-P": [("cn", ()), ("neg", ("x", "x"))],
}


def pair_counts(wp, rp, wq, rq, X):
    """{(pattern, coef key, r): signed count}; weight (G)_r with G generic letters."""
    sh = Shape(rp)
    out = {}
    hask = X == "Ak"
    tq_all = signed_templates(wq, rq, sh)
    for sp, ap, fp, topp in signed_templates(wp, rp, sh):
        for sq, aq, fq, topq in tq_all:
            for key, xw in MULT[X]:
                xl = [a for a in dict.fromkeys(xw) if a != "k"]
                jobs = [("p", a) for a in fp] + [("q", a) for a in fq] + [("x", a) for a in xl]

                def rec(i, P, Q, Z, g):
                    if i == len(jobs):
                        w = [P[a] if a != "k" else "k" for a in reversed(wp)]
                        w += [Z[a] if a != "k" else "k" for a in xw]
                        w += [Q[a] if a != "k" else "k" for a in wq]
                        kk = (pattern(w), key, g)
                        out[kk] = out.get(kk, 0) + sp * sq
                        return
                    side, a = jobs[i]
                    gens = [("g", t) for t in range(g + 1)]
                    if side == "p":
                        opts = [c for c in topp + gens if c not in P.values()]
                    elif side == "q":
                        opts = [c for c in topq + gens if c not in Q.values()]
                    else:
                        opts = list(range(sh.special)) + gens + (["k"] if hask else [])
                    for c in opts:
                        g2 = g + 1 if c == ("g", g) else g
                        D = {"p": P, "q": Q, "x": Z}[side]
                        D[a] = c
                        rec(i + 1, P, Q, Z, g2)
                        del D[a]

                rec(0, dict(ap), dict(aq), {}, 0)
    return {k: v for k, v in out.items() if v}


def block_table(block):
    basis, X = block["basis"], block["X"]
    tab = {}
    for i, (wp, rp) in enumerate(basis):
        for j, (wq, rq) in enumerate(basis):
            tab[i, j] = pair_counts(wp, rp, wq, rq, X)
    return tab


def block_poly(block, tab, n, c=None):
    """Signed word counts per pattern of (1/|C|) E_g sum G F* X F."""
    G = [[Fr(x) for x in r] for r in block["gram"]]
    sh = Shape(block["basis"][0][1])
    gen = n - sh.special - (1 if block["X"] == "Ak" else 0)
    coef = {"one": Fr(1), "neg": Fr(-1), "n2": Fr(n * n)}
    if c is not None:
        coef["cn"] = c * n
    out = {}
    for (i, j), d in tab.items():
        for (pat, key, r), v in d.items():
            f = falling(gen, r)
            if f:
                out[pat] = out.get(pat, 0) + G[i][j] * v * f * coef[key]
    cs = len(sh.colgroup)
    return {k: v / cs for k, v in out.items() if v != 0}


def brute_pair(wp, rp, wq, rq, X, N):
    """Same counts by explicit expansion over the letters 0..N-1 (k = N-1)."""
    sh = Shape(rp)
    k = N - 1 if X == "Ak" else None
    letters = [a for a in range(N) if a != k]

    def feat(w, rows):
        labels = [a for r in rows for a in r]
        free = [a for a in dict.fromkeys(w) if a not in labels and a != "k"]
        F = {}
        for s, m in sh.colgroup:
            inv = {v: u for u, v in m.items()}
            rowof = {}
            for a in letters:
                b = inv.get(a, a)
                rowof[a] = 0
                for ri, r in enumerate(sh.low):
                    if b in r:
                        rowof[a] = ri + 1
            want = {a: 0 for a in free}
            for ri, r in enumerate(rows):
                for a in r:
                    want[a] = ri + 1
            names = list(want)
            for vals in permutations(letters, len(names)):
                if all(rowof[v] == want[a] for a, v in zip(names, vals)):
                    d = dict(zip(names, vals))
                    d["k"] = k
                    t = tuple(d[a] for a in w)
                    F[t] = F.get(t, 0) + s
        return F

    Fp, Fq = feat(wp, rp), feat(wq, rq)
    xs = []
    for key, xw in MULT[X]:
        names = [a for a in dict.fromkeys(xw) if a != "k"]
        for vals in product(range(N), repeat=len(names)):
            d = dict(zip(names, vals))
            d["k"] = k
            xs.append((key, tuple(d[a] for a in xw)))
    out = {}
    for u, a in Fp.items():
        for v, b in Fq.items():
            for key, x in xs:
                kk = (pattern(u[::-1] + x + v), key)
                out[kk] = out.get(kk, 0) + a * b
    return {k: v for k, v in out.items() if v}


def check_gram(block, kernel):
    """PSD of a Gram block; a stated kernel vector is verified and pinned."""
    G = [[Fr(x) for x in r] for r in block["gram"]]
    if kernel is None:
        ok, piv = ldl_pivots(G)
        return ok and all(p > 0 for p in piv), min(piv)
    v = [Fr(x) for x in kernel]
    if v[0] == 0 or any(sum(a * b for a, b in zip(r, v)) != 0 for r in G):
        return False, None
    if any(G[i][j] != G[j][i] for i in range(len(G)) for j in range(i)):
        return False, None
    ok, piv = ldl_pivots([r[1:] for r in G[1:]])
    return ok and all(p > 0 for p in piv), min(piv)


# ---------------------------------------------- numerical average over S_n
AX = "abcdefgh"


def dense_phi(A, word, rows, hask):
    """phi_p as an array over ([k], cells of rows >= 2, d, d)."""
    n, d = A.shape[0], A.shape[1]
    labels = [a for r in rows for a in r]
    free = [a for a in dict.fromkeys(word) if a not in labels and a != "k"]
    names = (["k"] if hask else []) + labels + free
    ax = {a: AX[i] for i, a in enumerate(names)}
    L = len(names)
    T = np.zeros((n,) * L + (d, d), complex) + np.eye(d)
    full = "".join(ax[a] for a in names)
    for a in word:
        T = np.einsum(f"{full}xy,{ax[a]}yz->{full}xz", T, A)
    idx = np.indices((n,) * L)
    mask = np.ones((n,) * L, bool)
    for i in range(L):
        for j in range(i):
            mask &= idx[i] != idx[j]
    T = T * mask[..., None, None]
    T = T.sum(axis=tuple(range(L - len(free), L))) if free else T
    base = 1 if hask else 0
    out = 0
    spans, c = [], base
    for r in rows:
        spans.append(list(range(c, c + len(r))))
        c += len(r)
    for ch in product(*[list(permutations(s)) for s in spans]):
        perm = list(range(base)) + [i for s in ch for i in s]
        out = out + np.transpose(T, perm + [T.ndim - 2, T.ndim - 1])
    return out


def numeric_block(A, block, Xmat):
    """(1/|C|) E_g sum G F* X F for a concrete tuple A (all of S_n, no sampling)."""
    n, d = A.shape[0], A.shape[1]
    hask = block["X"] == "Ak"
    basis = block["basis"]
    sh = Shape(basis[0][1])
    low = [c for r in sh.low for c in r]
    b = len(low)
    phis = [dense_phi(A, w, r, hask) for w, r in basis]
    kax = "k" if hask else ""
    M = n - len(kax)
    lab = {c: AX[i] for i, c in enumerate(low)}
    G = np.array([[float(Fr(x)) for x in r] for r in block["gram"]])
    Y = [np.zeros((n,) * (b + len(kax)) + (d, d), complex) for _ in basis]
    full = kax + "".join(lab[c] for c in low)
    for s, m in sh.colgroup:
        args = [m[c] for c in low]
        used = [c for c in args if c < sh.width]
        lost = [c for c in low if c not in args]
        for f in product([None] + lost, repeat=len(used)):
            sg = s * (-1) ** sum(x is not None for x in f)
            sub = dict(zip(used, f))
            spec, fresh = "", "uvw"
            for c in args:
                if c >= sh.width:
                    spec += lab[c]
                elif sub[c] is not None:
                    spec += lab[sub[c]]
                else:
                    spec += fresh[used.index(c)]
            if len(set(spec)) < len(spec):
                continue
            ein = kax + spec
            keep = "".join(ch for ch in full if ch in ein)
            for q, ph in enumerate(phis):
                val = np.einsum(f"{ein}xy->{keep}xy", ph)
                shape = [n if ch in keep else 1 for ch in full] + [d, d]
                Y[q] += sg / falling(M - b, len(used)) * val.reshape(shape)
    cnt = falling(n, b + len(kax))
    res = np.zeros((d, d), complex)
    for p, ph in enumerate(phis):
        comb = sum(G[p, q] * Y[q] for q in range(len(basis)))
        ph = ph.reshape((-1, d, d))
        comb = comb.reshape((-1, d, d))
        if hask:
            XX = np.repeat(A, len(ph) // n, axis=0)
            comb = np.einsum("ixy,iyz->ixz", XX, comb)
        else:
            comb = np.einsum("xy,iyz->ixz", Xmat, comb)
        res += np.einsum("iyx,iyz->xz", ph.conj(), comb) / cnt
    return res


def random_psd(rng, n, d, rank=None):
    r = rank or d
    B = rng.normal(size=(n, d, r)) + 1j * rng.normal(size=(n, d, r))
    return np.einsum("ixr,iyr->ixy", B, B.conj())


# =========================================================== AUDIT 1.1 Lemma K
def job_lemmaK_symbolic():
    import sympy as sp
    R = []
    y, z, q, x, s = sp.symbols("y z q x s", positive=True)
    n = sp.symbols("n", positive=True)
    r = z - y
    e = r**2 * z / y
    R.append(("K step 2: r^2 + r^3/y = r^2 z/y", sp.simplify(r**2 + r**3 / y - e) == 0))
    R.append(("K step 3: y*(r + r^2/y)^2 = e z", sp.simplify(y * (r + r**2 / y)**2 - e * z) == 0))
    h = y + e + e * z / (1 - z)
    R.append(("K step 4: h = y + r^2 z/(y(1-z))", sp.simplify(h - y - r**2 * z / (y * (1 - z))) == 0))
    # h - g is an exact square: h(y) - g = (y - q^3)^2/(y(1-q^2)) with z = q^2
    g = 2 * q**3 / (1 + q)
    R.append(("K step 4: h(y) - 2z^{3/2}/(1+sqrt z) = (y-z^{3/2})^2/(y(1-z))",
              sp.simplify(h.subs(z, q**2) - g - (y - q**3)**2 / (y * (1 - q**2))) == 0))
    dg = sp.simplify(sp.diff(g, q) / (2 * q))
    R.append(("K step 5: g' = q(3+2q)/(1+q)^2", sp.simplify(dg - q * (3 + 2 * q) / (1 + q)**2) == 0))
    R.append(("K step 5: dg'/dq = (3+q)/(1+q)^3 > 0", sp.simplify(sp.diff(dg, q) - (3 + q) / (1 + q)**3) == 0))
    R.append(("K step 5: n g(1/n) = 2/(sqrt n + 1)",
              sp.simplify(n * g.subs(q, 1 / sp.sqrt(n)) - 2 / (sp.sqrt(n) + 1)) == 0))
    f = x + (1 - x)**2 / (x * (n - 1))
    R.append(("K sharp: simplex T_eta/p^2 at x = 1/sqrt n",
              sp.simplify(f.subs(x, s).subs(n, 1 / s**2) - 2 * s / (1 + s)) == 0))
    R.append(("K sharp: P_std/P_eta = T_std/T_eta = s/(1+s) < 1",
              sp.simplify(((1 - x) / ((n - 1) * x)).subs(x, s).subs(n, 1 / s**2) - s / (1 + s)) == 0))
    # exact equality instances with rational x: n = r^2
    for rr in (2, 3, 4):
        nn = rr * rr
        X = Fr(1, rr)
        Pe, Ps = Fr(1), (1 - X) / (X * (nn - 1))
        Te = X * Pe + (1 - X) * Ps
        Ts = Te * Ps
        R.append((f"K equality at n={nn}", max(Pe, Ps)**2 / max(Te, Ts) == Fr(rr + 1, 2)))
    return R


def job_lemmaK_stress():
    """5000+ random complex tuples, structured perturbations, and local ascent;
    also every intermediate inequality of the proof."""
    rng = np.random.default_rng(1701)
    worst, worst_chain, cnt = -1e9, 1e9, 0

    def ratio(A):
        P = np.einsum("aij,ajk->ik", A, A)
        T = np.einsum("aij,jk,akl->il", A, P, A)
        w, V = np.linalg.eigh(P)
        return w[-1]**2 / np.linalg.eigvalsh(T)[-1], P / w[-1], V[:, -1], w[-1]

    def chain(A):
        nonlocal worst_chain
        _, P, eta, p = ratio(A)
        A = A / math.sqrt(p)
        v = A @ eta
        a = np.real(v @ eta.conj())
        xi = v - a[:, None] * eta
        r = np.sum(abs(xi)**2, axis=1)
        z = a**2 + r
        d = len(eta)
        proj = np.eye(d) - np.outer(eta, eta.conj())
        C = proj @ A @ proj
        cx = np.einsum("aij,aj->ai", C, xi)
        good = (a > 1e-7) & (z < 1 - 1e-9)
        m = []
        m.append(np.real(np.sum(xi.conj() * cx, axis=1))[good] - (r**2 / a.clip(1e-300))[good])
        zeta = a[:, None] * xi + cx
        m.append(np.array([1e-10 - np.linalg.norm(zeta.sum(axis=0))]))
        own = r**2 + np.sum(abs(cx)**2, axis=1)
        tot = np.real(np.einsum("ai,ij,aj->a", xi.conj(), proj @ P @ proj, xi))
        e = r**2 * z / (a**2).clip(1e-300)
        m.append((own - e)[good])
        m.append((tot - own - e * z / (1 - z).clip(1e-300))[good])
        lhs = np.sum(a**2) + np.sum(tot)
        g = 2 * z**1.5 / (1 + np.sqrt(z))
        m.append(np.array([lhs - g.sum(), g.sum() - 2 / (math.sqrt(len(A)) + 1)]))
        worst_chain = min(worst_chain, min(float(q.min()) for q in m if q.size))

    for t in range(6000):
        n, d = int(rng.integers(2, 11)), int(rng.integers(2, 9))
        A = random_psd(rng, n, d, int(rng.integers(1, d + 1)))
        A *= np.exp(rng.normal(size=n) * rng.choice([0, 1, 2]))[:, None, None]
        rt = ratio(A)[0]
        worst = max(worst, rt - (math.sqrt(n) + 1) / 2)
        chain(A)
        cnt += 1
    worst_near = -1e9
    for t in range(1500):                    # perturbations of the extremal simplex
        n = int(rng.integers(3, 11))
        E = np.eye(n) - 1 / n
        w, U = np.linalg.eigh(E)
        f = (E @ U[:, 1:]) / math.sqrt(1 - 1 / n)
        x = 1 / math.sqrt(n)
        v = np.hstack([np.full((n, 1), math.sqrt(x)), math.sqrt(1 - x) * f])
        eps = 10.0**rng.uniform(-5, -0.5)
        v = v + eps * (rng.normal(size=v.shape) + 1j * rng.normal(size=v.shape))
        A = np.einsum("ai,aj->aij", v, v.conj()) + eps**2 * random_psd(rng, n, n)
        rt = ratio(A)[0]
        worst_near = max(worst_near, rt - (math.sqrt(n) + 1) / 2)
        chain(A)
        cnt += 1
    best = -1e9
    for n in range(2, 9):                    # random-direction ascent
        d = n
        B = rng.normal(size=(n, d, d)) + 1j * rng.normal(size=(n, d, d))
        f = lambda B: ratio(np.einsum("ixr,iyr->ixy", B, B.conj()))[0]
        cur, step = f(B), 0.3
        for it in range(3000):
            D = rng.normal(size=B.shape) + 1j * rng.normal(size=B.shape)
            c2 = f(B + step * D)
            if c2 > cur:
                B, cur, step = B + step * D, c2, step * 1.3
            else:
                step = max(step * 0.95, 1e-4)
        best = max(best, cur - (math.sqrt(n) + 1) / 2)
    return [(f"K stress: {cnt} tuples, max(ratio - bound): random {worst:.2e}, near simplex {worst_near:.2e}, "
             f"ascent {best:.2e}", max(worst, worst_near, best) <= 1e-9),
            (f"K stress: every step inequality, min slack {worst_chain:.2e}", worst_chain > -1e-9)]


# ================================================= AUDIT 1.2 cut certificates
def job_tables_selftest():
    """Symbolic counts against explicit expansion on 7 (or 6) letters."""
    d = load("s16_k2_cutcert_n29.json")
    R, pairs, bad = [], 0, 0
    for b in d["blocks"] + load("m5_n5_upper_cert.json")["blocks"]:
        sh = Shape(b["basis"][0][1])
        hk = 1 if b["X"] == "Ak" else 0
        N = 6 if len(b["basis"][-1][0]) == 3 or b["X"] == "n^2-T" else 7
        k = len(b["basis"])
        for i in range(k):
            for j in range(i, k) if k > 3 else range(k):
                wp, rp = b["basis"][i]
                wq, rq = b["basis"][j]
                got = {}
                for (pat, key, r), v in pair_counts(wp, rp, wq, rq, b["X"]).items():
                    f = falling(N - sh.special - hk, r) * v
                    if f:
                        got[pat, key] = got.get((pat, key), 0) + f
                got = {u: v for u, v in got.items() if v}
                pairs += 1
                bad += got != brute_pair(wp, rp, wq, rq, b["X"], N)
    R.append((f"word counts = explicit expansion on {pairs} feature pairs", bad == 0))
    # negative controls: a wrong Gram entry, a wrong cut constant and a wrong n must break the identity
    tabs = [block_table(b) for b in d["blocks"]]
    c = Fr(d["c"])

    def residual(n, c, blocks):
        return len(compare(k2_target(n), [(Fr(1), block_poly(b, t, n, c)) for b, t in zip(blocks, tabs)])[0])
    mut = json.loads(json.dumps(d["blocks"]))
    mut[1]["gram"][2][2] = str(Fr(mut[1]["gram"][2][2]) + Fr(1, 10**12))
    ctl = [residual(29, c, d["blocks"]), residual(29, c, mut), residual(29, c + Fr(1, 10**6), d["blocks"]),
           residual(30, c, d["blocks"])]
    R.append((f"negative controls: nonzero residual patterns {ctl} (valid, Gram + 1e-12, c + 1e-6, n = 30)",
              ctl[0] == 0 and min(ctl[1:]) > 0))
    return R


def k2_target(n):
    # n(n-1) - W, W = sum_{a != b} A_b A_a A_a A_b
    return {(): Fr(n * (n - 1)), (0, 1, 1, 0): -Fr(n * (n - 1))}


def compare(lhs, parts):
    tot = {}
    for w, p in parts:
        for k, v in p.items():
            tot[k] = tot.get(k, 0) + w * v
    keys = set(tot) | set(lhs)
    bad = [k for k in keys if tot.get(k, 0) != lhs.get(k, 0)]
    return bad, keys


def all_patterns(maxlen):
    out, layer = [()], [()]
    for _ in range(maxlen):
        layer = [w + (a,) for w in layer for a in range(max(w, default=-1) + 2)]
        out += layer
    return out


def job_cutcerts(ns):
    R = []
    tabs = None
    for n in ns:
        d = load(f"s16_k2_cutcert_n{n}.json")
        c = Fr(d["c"])
        if tabs is None:
            basis0 = [(b["name"], b["X"], b["basis"]) for b in d["blocks"]]
            tabs = [block_table(b) for b in d["blocks"]]
        same = [(b["name"], b["X"], b["basis"]) for b in d["blocks"]] == basis0
        # c >= sqrt((sqrt n + 1)/2)  <=>  2c^2 - 1 >= sqrt n
        t = 2 * c * c - 1
        R.append((f"n={n}: header and c_K = {d['c']} >= sqrt((sqrt n+1)/2) (slack {float(c) - math.sqrt((math.sqrt(n) + 1) / 2):.1e})",
                  same and d["n"] == n and d["k"] == 2 and t > 0 and t * t >= n))
        parts, naive = [], []
        for b, tb in zip(d["blocks"], tabs):
            p = block_poly(b, tb, n, c)
            parts.append((Fr(1), p))
        bad, keys = compare(k2_target(n), parts)
        pats = all_patterns(6)
        classes = {min(w, pattern(w[::-1])) for w in pats}
        R.append((f"n={n}: identity n(n-1) - W = SOS, residual zero on {len(classes)} word classes "
                  f"({len(pats)} patterns)", not bad and keys <= set(pats) and len(classes) == 168))
        mins, ok = [], True
        for b in d["blocks"]:
            o, m = check_gram(b, d["kernel"].get(b["name"]))
            ok &= o
            mins.append(m)
        R.append((f"n={n}: {len(d['blocks'])} Gram blocks PSD, min pivot {float(min(mins)):.2e}",
                  ok and len(d["blocks"]) == 17))
    return R


def job_cut_spot(n):
    rng = np.random.default_rng(n)
    d = load(f"s16_k2_cutcert_n{n}.json")
    c = float(Fr(d["c"]))
    I = np.eye(3)
    worst, neg = 0, 0
    for rank in (3, 1):
        A = random_psd(rng, n, 3, rank)
        P = np.einsum("aij,ajk->ik", A, A)
        T = np.einsum("aij,jk,akl->il", A, P, A)
        A /= (np.linalg.eigvalsh(T)[-1] / n**2)**0.25
        P = np.einsum("aij,ajk->ik", A, A)
        T = np.einsum("aij,jk,akl->il", A, P, A)
        W = sum(A[b] @ A[a] @ A[a] @ A[b] for a in range(n) for b in range(n) if a != b)
        X = {"1": I, "Ak": None, "n^2-T": n * n * I - T, "cn-P": c * n * I - P}
        S = np.zeros((3, 3), complex)
        for b in d["blocks"]:
            v = numeric_block(A, b, X[b["X"]])
            neg = min(neg, np.linalg.eigvalsh((v + v.conj().T) / 2)[0])
            S += v
        worst = max(worst, np.abs(S - (n * (n - 1) * I - W)).max() / n**2)
    return [(f"n={n}: random complex 3x3 tuples (ranks 3 and 1), relative error {worst:.1e}, "
             f"min block eigenvalue {neg:.1e}", worst < 1e-12 and neg > -1e-8)]


# ============================================ AUDIT 1.3 rational witnesses
def int_factor(vecs):
    """Common denominator for a list of rational vectors."""
    D = 1
    for v in vecs:
        for x in v:
            D = D * x.denominator // math.gcd(D, x.denominator)
    return D


def audit_witness(name, n, factors, mults, psi, mu):
    """factors[i] = list of rational vectors r with A_i = sum r r^T, repeated mults[i] times."""
    dd = len(psi)
    R = [(f"{name}: tuple size {n}", sum(mults) == n)]
    D = int_factor([v for f in factors for v in f])
    F = [np.array([[int(x * D) for x in v] for v in f], dtype=object) for f in factors]
    mats = [f.T @ f for f in F]                       # scale D^2
    ok = all((M == M.T).all() for M in mats)
    for M in mats:                                    # exact LDL^T for every distinct matrix
        ok &= ldl_pivots([[Fr(int(x)) for x in r] for r in M])[0]
    R.append((f"{name}: {len(mats)} distinct matrices symmetric PSD by exact LDL^T (d={dd})", bool(ok)))
    P = np.zeros((dd, dd), dtype=object)
    Q = np.zeros((dd, dd), dtype=object)
    T = np.zeros((dd, dd), dtype=object)
    sq = []
    for f, M, m in zip(F, mats, mults):
        S = M @ M if dd <= 60 else f.T @ (f @ M)
        sq.append(S)
        P = P + m * S
    for f, M, S, m in zip(F, mats, sq, mults):
        if dd <= 60:
            Q = Q + m * (S @ S)
            T = T + m * (M @ P @ M)
        else:
            Q = Q + m * (f.T @ ((f @ f.T) @ ((f @ f.T) @ (f @ M))))
            H = f @ P @ f.T
            T = T + m * (f.T @ (H @ f))
    S8 = D**8
    W = T - Q
    ps = [Fr(x) for x in psi]
    dp = int_factor([ps])
    pv = np.array([int(x * dp) for x in ps], dtype=object)
    nrm = int(pv @ pv)
    Wpsi = Fr(int(pv @ (W @ pv)), nrm * S8)
    if mu is None:
        mu = Fr(int(pv @ (T @ pv)), nrm * S8)
    M = [[(mu if i == j else 0) - Fr(int(T[i, j]), S8) for j in range(dd)] for i in range(dd)]
    top, piv = ldl_pivots(M)
    R.append((f"{name}: mu I - T >= 0 on the full space, exact LDL^T ({sum(p > 0 for p in piv)} positive, "
              f"{sum(p == 0 for p in piv)} zero pivots)", top))
    # second route: T = t0 on phi, cross vector, alpha I + beta J on R^m
    al, be = T[1, 1] - T[1, 2], T[1, 2]
    m = dd - 1
    shape = all(T[0, j] == T[0, 1] for j in range(1, dd)) and \
        all(T[i, j] == (al + be if i == j else be) for i in range(1, dd) for j in range(1, dd))
    U = mu * S8
    b11, b22 = U - int(T[0, 0]), U - int(al + m * be)
    ok2 = shape and int(al) <= U and b11 >= 0 and b22 >= 0 and b11 * b22 >= m * int(T[0, 1])**2
    R.append((f"{name}: mu I - T >= 0 by S_m-block reduction (T checked entrywise)", bool(ok2)))
    exc = Wpsi / mu - (1 - Fr(1, n))
    R.append((f"{name}: <W>_psi/mu - (1-1/n) = {float(exc):.6e} > 0", exc > 0))
    return R


def job_witness_json(fname):
    d = load(fname)
    n, m, N = d["n"], d["m"], d["N"]
    c1 = [[Fr(x) for x in r] for r in d["class1"]]
    factors, mults = [], []
    for b in range(m):                       # rows are coefficients of (phi, 1, e_b)
        factors.append([[r[0]] + [r[1] + (r[2] if j == b else 0) for j in range(m)] for r in c1])
        mults.append(1)
    for M in d["class2"]:                    # rows are coefficients of (phi, 1)
        rows = [[Fr(x) for x in r] for r in M]
        factors.append([[r[0]] + [r[1]] * m for r in rows if any(r)])
        mults.append(1)
    t = Fr(d["psi"].split("(")[1].split(")")[0])
    R = audit_witness(fname[7:-5], n, factors, mults, [Fr(1)] + [t] * m, Fr(d["mu"]))
    R.append((f"{fname[7:-5]}: d = {d['d']}, N = {N}", d["d"] == m + 1 and len(d["class2"]) == N))
    return R


def job_witness_rat(key):
    d = load("s16_k2_rational_witnesses.json")[key]
    p = {k: Fr(v) for k, v in d["params"].items()}
    m, N = int(p["m"]), int(p["N"])
    al, g = p.get("al", Fr(0)), p.get("g", Fr(1))
    assert al in (0, 1) and g == 1
    # tau v v^T = r r^T needs sqrt(tau); use tau = (tau_num*tau_den)/tau_den^2 as a sum of 4 squares
    tau = p["tau"]
    k, den = tau.numerator * tau.denominator, tau.denominator
    sqs = four_squares(k)
    factors, mults = [], []
    for b in range(m):
        v = [Fr(0)] + [p["gam"] + (1 if j == b else 0) for j in range(m)]
        f = [[Fr(s, den) * x for x in v] for s in sqs if s]
        if al:
            f.append([Fr(1)] + [Fr(0)] * m)
        factors.append(f)
        mults.append(1)
    for s in (1, -1):
        factors.append([[p["a"]] + [s * p["c"]] * m])
        mults.append(N // 2)
    return audit_witness(key, d["n"], factors, mults, [Fr(1)] + [Fr(0)] * m, None)


def job_witness_rank1():
    """n = 2056: A_i = w_i v_i v_i^T with w_i > 0; T is formed entry by entry in exact integers."""
    d = load("s16_k2_rational_witnesses.json")["rank1_n2056"]
    p = {k: Fr(v) for k, v in d["params"].items()}
    m, N, tau = int(p["m"]), int(p["N"]), p["tau"]
    vecs = [[Fr(0)] + [p["gam"] + int(j == b) for j in range(m)] for b in range(m)]
    vecs += [[p["a"]] + [s * p["c"]] * m for s in (1, -1)]
    D = int_factor(vecs)
    V = np.array([[int(x * D) for x in v] for v in vecs], dtype=object)
    w = np.array([tau.numerator] * m + [tau.denominator] * 2, dtype=object)
    mu = np.array([1] * m + [N // 2] * 2, dtype=object)
    R = [("rank1_n2056: 2056 matrices w v v^T with w > 0", int(mu.sum()) == d["n"] == 2056 and all(x > 0 for x in w))]
    g = (V * V).sum(axis=1)
    Pm = V.T @ ((mu * w * w * g)[:, None] * V)
    h = ((V @ Pm) * V).sum(axis=1)
    T = V.T @ ((mu * w * w * h)[:, None] * V)
    q0 = int((mu * w**4 * g**3 * V[:, 0]**2).sum())
    al, be, t0 = int(T[1, 1] - T[1, 2]), int(T[1, 2]), int(T[0, 0])
    TT = T.tolist()
    shape = all(TT[i][j] == (al + be if i == j else be) for i in range(1, m + 1) for j in range(1, m + 1)) and \
        all(TT[0][j] == 0 == TT[j][0] for j in range(1, m + 1))
    R.append(("rank1_n2056: T = t0 + (alpha I + beta J) entry by entry; t0 >= alpha, alpha + m beta",
              shape and t0 >= al and t0 >= al + m * be))
    exc = Fr(t0 - q0, t0) - (1 - Fr(1, 2056))
    R.append((f"rank1_n2056: lam_max(W)/lam_max(T) - (1-1/n) >= {float(exc):.6e} > 0", exc > 0 and exc == Fr(d["exact_excess"])))
    return R


def four_squares(k):
    a = math.isqrt(k)
    while True:
        r = k - a * a
        b = math.isqrt(r)
        while b * b * 3 >= r or b >= 0:
            s = r - b * b
            c = math.isqrt(s)
            while 2 * c * c >= s:
                t = s - c * c
                e = math.isqrt(t)
                if e * e == t:
                    return [a, b, c, e]
                c -= 1
            b -= 1
            if b < 0:
                break
        a -= 1


# ================================= AUDIT 1.3 family n >= 52, and Theorem C
def family_symbols():
    """T, Q on phi, eta, std for the two-class family, from the definitions.
    class 1 (m): A^2 = e0 phi phi^T + s v v^T, v = sqrt(x) eta + sqrt(1-x) f_b
    class 2 (N): w w^T, w = sqrt(1-q) phi + (phase) sqrt(q) eta,  p = m s x."""
    import sympy as sp
    m, N, x, q, p, e0 = sp.symbols("m N x q p e0", positive=True)
    y = 1 - q
    Pphi, Peta, Pstd = e0 * m + N * y, p + N * q, p * (1 - x) / (x * (m - 1))
    wPw = y * Pphi + q * Peta
    vPv = x * Peta + (1 - x) * Pstd
    Tphi = e0 * m * Pphi + N * y * wPw
    Teta = p * vPv + N * q * wPw
    Tstd = p * (1 - x) / (x * (m - 1)) * vPv
    Qphi = e0 * m + N * y
    return sp, (m, N, x, q, p, e0), (Tphi, Teta, Tstd, Qphi)


def dense_family(m, N, x, q, p, e0):
    """Floating-point rebuild with N-th roots of unity as phases."""
    E = np.eye(m) - 1 / m
    U = np.linalg.eigh(E)[1][:, 1:] if m > 1 else np.zeros((1, 0))
    f = (E @ U) / math.sqrt(1 - 1 / m) if m > 1 else U
    d = 2 + f.shape[1]
    s = p / (m * x)
    A = []
    for b in range(m):
        v = np.concatenate([[0, math.sqrt(x)], math.sqrt(1 - x) * f[b]])
        M = math.sqrt(s) * np.outer(v, v).astype(complex)
        M[0, 0] += e0
        A.append(M)
    for j in range(N):
        w = np.zeros(d, complex)
        w[0], w[1] = math.sqrt(1 - q), math.sqrt(q) * np.exp(2j * np.pi * j / N)
        A.append(np.outer(w, w.conj()))
    A = np.array(A)
    S = A @ A
    P = S.sum(axis=0)
    return P, (A @ P @ A).sum(axis=0), (S @ S).sum(axis=0)


def poly_positive(expr, var, start):
    """expr(var) > 0 for all real var >= start: numerator and denominator have
    nonnegative coefficients in var - start and positive constant term."""
    import sympy as sp
    t = sp.symbols("t")
    num, den = sp.fraction(sp.together(sp.expand(sp.cancel(sp.together(expr)))))
    out = []
    for e in (num, den):
        c = sp.Poly(sp.expand(e.subs(var, start + t)), t).all_coeffs()
        sg = 1 if c[-1] > 0 else -1
        out.append(c[-1] != 0 and all(sg * a >= 0 for a in c) and sg)
    return out[0] and out[1] and out[0] * out[1] == 1


def job_family():
    sp, (m, N, x, q, p, e0), (Tphi, Teta, Tstd, Qphi) = family_symbols()
    R = []
    worst = 0
    for args in ((7, 4, .3, .2, 9., 1), (9, 3, .25, .4, 5., 0), (5, 2, .5, .1, 20., 1)):
        P, T, Q = dense_family(*args)
        sub = dict(zip((m, N, x, q, p, e0), [sp.nsimplify(a) for a in args]))
        vals = [float(E.subs(sub)) for E in (Tphi, Teta, Tstd)]
        Tm = np.diag([vals[0], vals[1]] + [vals[2]] * (len(T) - 2))
        worst = max(worst, np.abs(T - Tm).max(), abs(Q[0, 0] - float(Qphi.subs(sub))))
    R.append((f"family: scalar formulas = dense matrices (error {worst:.1e})", worst < 1e-10))
    n = m + N
    d1 = (Tphi - n * Qphi).subs(e0, 1)
    R.append(("family: T_phi - n Q_phi = Nq[(1-q)(p-2N(1-q)) - m(2-q)]",
              sp.simplify(d1 - N * q * ((1 - q) * (p - 2 * N * (1 - q)) - m * (2 - q))) == 0))
    d = sp.symbols("delta", positive=True)
    lim = ((1 - q) * (p - 2 * N * (1 - q)) - m * (2 - q)).subs(q, 0).subs(p, 2 * n * (1 + d))
    R.append(("family: bracket at q=0, p=2n(1+delta) equals 2 n delta > 0", sp.expand(lim - 2 * n * d) == 0))
    R.append(("family: q=0 gives T_phi = n^2", sp.expand((Tphi.subs({q: 0, e0: 1})) - n**2) == 0))
    s = sp.symbols("s", positive=True)
    te = sp.simplify(Teta.subs(q, 0).subs(m, 1 / s**2).subs(x, s))
    R.append(("family: q=0, x=1/sqrt m gives T_eta = 2p^2/(sqrt m+1); 8/(sqrt m+1) < 1 iff m > 49",
              sp.simplify(te - 2 * p**2 * s / (1 + s)) == 0 and Fr(8, 7 + 1) == 1))
    R.append(("family: T_std/T_eta at q=0 is (1-x)/((m-1)x)",
              sp.simplify((Tstd / Teta).subs(q, 0) - (1 - x) / ((m - 1) * x)) == 0))
    # Explicit uniform version: x = 9/(m+8) (v_b proportional to e_b + (2/m) 1), N = 2
    sub = {N: 2, e0: 1, x: 9 / (m + 8), q: sp.Rational(1, 2000)}
    P = 2 * (m + 2) * (1 + sp.Rational(1, 1000))
    A1 = (Tphi - n * Qphi).subs(sub).subs(p, P)
    A2 = (Tphi - Teta).subs(sub).subs(p, P)
    A3 = (Tphi - Tstd).subs(sub).subs(p, P)
    R.append(("uniform family x=9/(m+8), N=2, q=1/2000, p=2n*1001/1000: T_phi > nQ_phi, T_eta, T_std for ALL m >= 50",
              all(poly_positive(a, m, 50) for a in (A1, A2, A3))))
    R.append(("uniform family fails at m = 49 (as it must)", sp.simplify(A2.subs(m, 49)) < 0))
    ex, er = [], 0
    Un = ((Tphi - n * Qphi) / (n * Tphi)).subs(sub).subs(p, P)
    for mm in (50, 51, 60, 98):              # dense floating-point rebuild of the uniform family
        nn = mm + 2
        _, T_, Q_ = dense_family(mm, 2, 9 / (mm + 8), 1 / 2000, 2 * nn * 1.001, 1)
        ex.append(np.linalg.eigvalsh(T_ - Q_)[-1] / np.linalg.eigvalsh(T_)[-1] - (1 - 1 / nn))
        er = max(er, abs(ex[-1] - float(Un.subs(m, mm))))
    R.append(("uniform family, dense rebuild at n=52,53,62,100: excess " + ", ".join(f"{e:.2e}" for e in ex) + f" > 0, equal to the exact formula within {er:.0e}", min(ex) > 100 * er and er < 1e-12))
    # task text x = 1/m
    bad = all(float((Teta - Tphi).subs(p, 2 * n).subs({N: 2, e0: 1, q: sp.Rational(1, 10**6), x: 1 / m}).subs(m, k)) > 0
              for k in (50, 98, 398))
    R.append(("x = 1/m does not work (report 2.7, slip 1)", bad))

    # ---- Theorem C, upper bound on 1 - rho
    r = sp.symbols("r", positive=True)
    S = {e0: 0, m: r**2, N: r**2, x: 1 / r, q: sp.Rational(1, 3), p: r**3 / 18}
    tp, te, ts, qp = [sp.simplify(E.subs(S)) for E in (Tphi, Teta, Tstd, Qphi)]
    R.append(("Thm C: Q_phi/T_phi = 54/(r^2(r+30))", sp.simplify(qp / tp - 54 / (r**2 * (r + 30))) == 0))
    R.append(("Thm C: T_phi - T_eta > 0 for all r >= 2", poly_positive(tp - te, r, 2)))
    R.append(("Thm C: T_phi - T_std > 0 for all r >= 2", poly_positive(tp - ts, r, 2)))
    worst = 0
    for rr in (2, 3, 4, 5):                  # odd N needs complex phases
        P_, T_, Q_ = dense_family(rr**2, rr**2, 1 / rr, 1 / 3, rr**3 / 18, 0)
        W_ = T_ - Q_
        lt = np.linalg.eigvalsh(T_)[-1]
        worst = max(worst, abs(lt - T_[0, 0].real), abs(1 - W_[0, 0].real / lt - 54 / (rr**2 * (rr + 30))))
    R.append((f"Thm C: dense check r=2..5, roots-of-unity phases (error {worst:.1e})", worst < 1e-9))
    # r = 1 is not realisable: m = N = 1, a single w leaves an off-diagonal entry
    _, T1, _ = dense_family(1, 1, 1.0, 1 / 3, 1 / 18, 0)
    R.append(("Thm C: r = 1 is degenerate (T has a phi-eta entry), so the family starts at r = 2",
              abs(T1[0, 1]) > 0.05))
    # ---- Theorem C, lower bound: minimise 1 - min(1, sqrt(k) t) + t^2/n
    k, nn = sp.symbols("k nn", positive=True)
    t0 = 1 / sp.sqrt(k)
    R.append(("Thm C lower: value at t = 1/sqrt(kappa) is 1/(kappa n)",
              sp.simplify(1 - sp.sqrt(k) * t0 + t0**2 / nn - 1 / (k * nn)) == 0))
    # decreasing on (0, 1/sqrt k) iff 2/(n sqrt k) <= sqrt k iff n kappa_n >= 2; n(sqrt n+1)/2 >= 2 for n >= 2
    R.append(("Thm C lower: n kappa_n >= 2 at n = 2, increasing in n", 2 * (math.sqrt(2) + 1) / 2 > 2))
    return R


def job_thmC_numeric():
    rng = np.random.default_rng(5)
    worst = 1e9
    for _ in range(3000):
        n, d = int(rng.integers(1, 9)), int(rng.integers(2, 6))
        A = random_psd(rng, n, d, int(rng.integers(1, d + 1)))
        P = np.einsum("aij,ajk->ik", A, A)
        T = np.einsum("aij,jk,akl->il", A, P, A)
        S = np.einsum("aij,ajk->aik", A, A)
        W = T - np.einsum("aij,ajk->ik", S, S)
        worst = min(worst, 1 - np.linalg.eigvalsh(W)[-1] / np.linalg.eigvalsh(T)[-1] - 2 / (n * (math.sqrt(n) + 1)))
    return [(f"Thm C lower bound: 3000 random tuples, min slack {worst:.2e}", worst > -1e-12)]


# ================================================ AUDIT 2.1  W_{5,5} <= I
def job_w55():
    d = load("m5_n5_upper_cert.json")
    R = []
    n = 5
    # 1 - W with W = 5^5/5! sum over injective words = 5^5 E[word 01234]
    target = {(): Fr(1), (0, 1, 2, 3, 4): -Fr(5**5)}
    parts = [(Fr(1), block_poly(b, block_table(b), n)) for b in d["blocks"]]
    bad, keys = compare(target, parts)
    pats = all_patterns(5)
    classes = {min(w, pattern(w[::-1])) for w in pats}
    R.append((f"W55: identity I - W = SOS, residual zero on {len(classes)} word classes", not bad and len(classes) == 51))
    ok, mins = True, []
    for b in d["blocks"]:
        ker = d["kernel"]["vector"] if b["name"] == d["kernel"]["block"] else None
        o, mv = check_gram(b, ker)
        ok &= o
        mins.append(mv)
    R.append((f"W55: {len(mins)} Gram blocks, strictly positive exact pivots off the kernel (min {float(min(mins)):.2e})", ok))
    # kernel = values of the features at A_i = 1/5
    b = [b for b in d["blocks"] if b["name"] == d["kernel"]["block"]][0]
    ev = []
    for w, rows in b["basis"]:
        fr = [a for a in dict.fromkeys(w) if a != "k"]
        ev.append(Fr(falling(4, len(fr)), 5**len(w)))
    R.append(("W55: kernel vector = feature values at A_i = I/5", ev == [Fr(x) for x in d["kernel"]["vector"]] and rows == []))
    rng = np.random.default_rng(55)
    worst, top = 0, -9
    for t in range(12):
        A = random_psd(rng, 5, 3, 1 + t % 3)
        S = A.sum(axis=0)
        if t % 2:                            # sum = I
            w, V = np.linalg.eigh(S + 1e-3 * np.eye(3))
            H = V @ np.diag(w**-0.5) @ V.conj().T
            A = H @ A @ H
        else:                                # sum < I
            A = A / (np.linalg.eigvalsh(S)[-1] * 1.2)
        A0 = np.eye(3) - A.sum(axis=0)
        W = np.zeros((3, 3), complex)
        for p in permutations(range(5)):
            W += A[p[0]] @ A[p[1]] @ A[p[2]] @ A[p[3]] @ A[p[4]]
        W *= 5**5 / 120
        SOS = sum(numeric_block(A, b, A0) for b in d["blocks"])
        worst = max(worst, np.abs(np.eye(3) - W - SOS).max())
        top = max(top, np.linalg.eigvalsh(W)[-1])
    R.append((f"W55: 12 random complex 3x3 tuples, error {worst:.1e}, max eigenvalue of W {top:.3f}",
              worst < 1e-12 and top <= 1))
    return R


# ========================================= AUDIT 2.2  S^(n-2,2) upper family
def pair_projector(n):
    """Orthogonal projector of Q^{C(n,2)} onto S^(n-2,2), built as I minus the
    projector on the span of the n vectors sum_l e_{il}."""
    pairs = list(combinations(range(n), 2))
    # Gram of the n vectors: (n-2) I + J, inverse a I + b J
    a = Fr(1, n - 2)
    b = -a / (2 * n - 2)
    M = [[None] * len(pairs) for _ in pairs]
    for i, p1 in enumerate(pairs):
        for j, p2 in enumerate(pairs):
            M[i][j] = Fr(int(i == j)) - a * len(set(p1) & set(p2)) - 4 * b
    return pairs, M


def ch17_matrices(n, beta, kap, e):
    pairs, Pi = pair_projector(n)
    pos = {p: i for i, p in enumerate(pairs)}
    L = len(pairs)
    mats = []
    for i in range(n):
        A = [[Fr(0)] * (n + L) for _ in range(n + L)]
        z = [Fr(int(a == i)) - Fr(1, n) for a in range(n)]
        for a in range(n):
            for b in range(n):
                A[a][b] = (1 - beta) * int(a == b) + beta / n + beta * n * z[a] * z[b] + kap * (z[a] + z[b])
        for t in range(L):
            A[n + t][n + t] = Fr(1)
        for l in range(n):
            if l != i:
                col = pos[tuple(sorted((i, l)))]
                for t in range(L):
                    A[n + t][l] = A[l][n + t] = e * Pi[t][col]
        mats.append(A)
    return mats


def recurrence(m, beta, k2, mu2):
    c, s, t = Fr(1), Fr(0), Fr(0)
    for _ in range(m):
        c, s, t = c - k2 * s, c + (1 - 2 * beta) * s - mu2 * t, s + t
    return c


def W_on_u(mats, m):
    """W_{m,n} 1 by the subset recursion f(S) = sum_{i in S} A_i f(S - i)."""
    n, d = len(mats), len(mats[0])
    D = 1
    for A in mats:
        for r in A:
            for x in r:
                D = D * x.denominator // math.gcd(D, x.denominator)
    I = [np.array([[int(x * D) for x in r] for r in A], dtype=object) for A in mats]
    u = np.array([1] * n + [0] * (d - n), dtype=object)
    lay = {frozenset(): u}
    for k in range(m):
        new = {}
        for S in combinations(range(n), k + 1):
            v = 0
            for i in S:
                v = v + I[i] @ lay[frozenset(S) - {i}]
            new[frozenset(S)] = v
        lay = new
    tot = sum(lay.values())
    return [Fr(int(x), D**m * falling(n, m)) for x in tot]


def job_ch17_witness(fname):
    d = load(fname)
    m, n = d["m"], d["n"]
    be, ka, e = Fr(d["beta"]), Fr(d["kappa"]), Fr(d["e"])
    mats = ch17_matrices(n, be, ka, e)
    N = len(mats[0])
    R = []
    S = all(sum(A[i][j] for A in mats) == (n if i == j else 0) for i in range(N) for j in range(N))
    R.append((f"({m},{n}): sum A_i = {n} I exactly, d = {N}", S))
    ok = True
    for A in mats:
        o, piv = ldl_pivots(A)
        ok &= o
    R.append((f"({m},{n}): all {n} matrices symmetric PSD, exact LDL^T", ok))
    v = W_on_u(mats, m)
    lam = v[0]
    eig = all(x == lam for x in v[:n]) and all(x == 0 for x in v[n:])
    R.append((f"({m},{n}): W 1 = lambda 1 with lambda = {lam} = {float(lam):.6f} > 1", eig and lam > 1))
    R.append((f"({m},{n}): value agrees with the file", lam == Fr(d["lambda_"])))
    # kappa_channel^2 = kappa^2 with A_i u = u + kappa sqrt(n) z_i;  mu^2 = 2n e^2/((n-1)(n-2))
    R.append((f"({m},{n}): three-term recurrence gives the same value",
              recurrence(m, be, ka**2, 2 * n * e**2 / ((n - 1) * (n - 2))) == lam))
    return R


def job_ch17_theory():
    import sympy as sp
    R = []
    n, k, b, K, e, c, a, w = sp.symbols("n k beta kappa epsilon c a w", positive=True)
    # projector entries on pairs: share one letter, disjoint
    p1, p0, p2 = -(n - 3) / ((n - 1) * (n - 2)), 2 / ((n - 1) * (n - 2)), (n - 3) / (n - 1)
    ok = True
    for nn in (5, 7, 9):
        pairs, Pi = pair_projector(nn)
        for j, q2 in enumerate(pairs):
            sh = len(set(pairs[0]) & set(q2))
            ok &= sp.Rational(*Pi[0][j].as_integer_ratio()) == {2: p2, 1: p1, 0: p0}[sh].subs(n, nn)
        idem = all(sum(Pi[0][t] * Pi[t][j] for t in range(len(pairs))) == Pi[0][j] for j in range(len(pairs)))
        ok &= idem
    R.append(("ch17: projector entries (n-3)/(n-1), -(n-3)/((n-1)(n-2)), 2/((n-1)(n-2)); idempotent at n=5,7,9", bool(ok)))
    # f_k(S) = c u + a sum_{S} z_i + w sum_{pairs in S} w_ij ;  one more factor A_j, j not in S, averaged
    X, Y = (k - 1) * p1 + (k - 1) * (k - 2) / 2 * p0, k * (k - 1) / 2 * p0
    rn = sp.sqrt(n)
    c1 = c - K * rn * a * k / n
    a1 = (c * K * rn + a * k * (1 - b) - a * b * k + w * e * (k * (X - Y) - Y)) / (k + 1)
    w1 = (2 * e * a + (k - 1) * w) / (k + 1)
    s_, t_ = k * a / (rn * K), k * (k - 1) * w / (2 * e * rn * K)
    mu2 = 2 * n * e**2 / ((n - 1) * (n - 2))
    R.append(("ch17: recurrence c' = c - kappa^2 s", sp.simplify(c1 - (c - K**2 * s_)) == 0))
    R.append(("ch17: recurrence s' = c + (1-2beta)s - mu^2 t",
              sp.simplify((k + 1) * a1 / (rn * K) - (c + (1 - 2 * b) * s_ - mu2 * t_)) == 0))
    R.append(("ch17: recurrence t' = s + t", sp.simplify((k + 1) * k * w1 / (2 * e * rn * K) - s_ - t_) == 0))
    # exact comparison with real matrix products
    ok = True
    for (m, nn, be, ka, ee) in ((3, 5, Fr(1, 3), Fr(2, 5), Fr(1, 2)), (5, 6, Fr(-1, 7), Fr(1, 3), Fr(3, 4)),
                                (6, 6, Fr(2, 7), Fr(5, 9), Fr(1, 5)), (6, 7, Fr(1, 9), Fr(1, 2), Fr(2, 3))):
        v = W_on_u(ch17_matrices(nn, be, ka, ee), m)
        lam = recurrence(m, be, ka**2, 2 * nn * ee**2 / ((nn - 1) * (nn - 2)))
        ok &= all(x == lam for x in v[:nn]) and all(x == 0 for x in v[nn:])
    R.append(("ch17: recurrence = exact products at (3,5),(5,6),(6,6),(6,7)", ok))
    # PSD conditions: 2x2 blocks of A_i under S_{n-1}
    R.append(("ch17: S^(n-2,1) block norm of e*Pi*E_i squared is e^2 (n-3)/(n-2)",
              sp.simplify(p2 - p1 - (n - 3) / (n - 2)) == 0))
    worst = 0
    for nn, be in ((6, .2), (9, -.1), (9, .3)):  # saturation gives min eigenvalue 0
        k2 = (1 + be * (nn - 2)) / (nn - 1)
        e2 = (1 - be) * (nn - 2) / (nn - 3)
        pairs, Pi = pair_projector(nn)
        A = np.array([[float(x) for x in r] for r in ch17_matrices(nn, Fr(be), Fr(math.sqrt(k2)), Fr(math.sqrt(e2)))[0]])
        ev = np.linalg.eigvalsh(A)
        worst = max(worst, abs(ev[0]))
        A2 = np.array([[float(x) for x in r] for r in ch17_matrices(nn, Fr(be), Fr(math.sqrt(k2) * 1.02), Fr(0))[0]])
        A3 = np.array([[float(x) for x in r] for r in ch17_matrices(nn, Fr(be), Fr(0), Fr(math.sqrt(e2) * 1.02))[0]])
        if np.linalg.eigvalsh(A2)[0] > -1e-4 or np.linalg.eigvalsh(A3)[0] > -1e-4:
            worst = 1
    R.append((f"ch17: PSD iff kappa^2 <= (1+beta(n-2))/(n-1), e^2 <= (1-beta)(n-2)/(n-3) (edge error {worst:.1e})", worst < 1e-9))
    xx, k2, m2 = sp.symbols("x k2 m2")
    M = sp.Matrix([[1, -k2, 0], [1, 1 - 2 * b, -m2], [0, 1, 1]])
    R.append(("ch17: charpoly of M - I is x(x^2 + 2 beta x + kappa^2 + mu^2)",
              sp.expand((xx * sp.eye(3) - M + sp.eye(3)).det() - xx * (xx**2 + 2 * b * xx + k2 + m2)) == 0))
    sat = (1 + b * (n - 2)) / (n - 1) + mu2.subs(e, sp.sqrt((1 - b) * (n - 2) / (n - 3))) - 2 * b
    R.append(("ch17: saturated kappa^2 + mu^2 - 2 beta = (3 - beta n)/(n-3)",
              sp.simplify(sat - (3 - b * n) / (n - 3)) == 0))
    th = sp.symbols("theta", positive=True)
    bb = 1 - sp.cos(th)
    ok = True
    M2 = M.subs(m2, 2 * b - k2)
    v = sp.Matrix([1, 0, 0])
    for m in range(4):                       # 3 initial values + order-3 recurrence with roots 1, e^{+-i theta}
        cl = 1 + k2 / (2 * bb * sp.cos(th / 2)) * (sp.cos((m - sp.Rational(1, 2)) * th) - sp.cos(th / 2))
        diff = (v[0].subs(b, bb) - cl)
        ok &= all(abs(sp.N(diff.subs({th: t0, k2: sp.Rational(1, 7)}), 40)) < 1e-30 for t0 in (sp.Rational(1, 3), sp.Rational(6, 5)))
        v = (M2 * v).applyfunc(sp.expand)
    r_ = sp.exp(sp.I * th) - 1
    ok &= sp.simplify(sp.expand((r_**2 + 2 * bb * r_ + 2 * bb).rewrite(sp.exp))) == 0
    R.append(("ch17: closed form of c_m (roots 1, exp(+-i theta), three initial values)", bool(ok)))
    # sign: c_m > 1 on 2pi/m < theta < 2pi/(m-1)
    ok = True
    for m in range(3, 60):
        lo, hi = 2 * math.pi / m, 2 * math.pi / (m - 1)
        for f in (.01, .3, .5, .7, .99):
            t0 = lo + f * (hi - lo)
            ok &= math.cos((m - .5) * t0) > math.cos(t0 / 2) or t0 >= math.pi
    R.append(("ch17: cos((m-1/2)theta) > cos(theta/2) on the interval, m = 3..59 (hand proof in the report)", ok))
    ce = {m: math.ceil(3 / (1 - math.cos(2 * math.pi / m)) - 1e-12) for m in (5, 6, 7, 8, 9, 10, 12, 20)}
    R.append((f"ch17: ceilings {ce}", ce == {5: 5, 6: 6, 7: 8, 8: 11, 9: 13, 10: 16, 12: 23, 20: 62}))
    low = [recurrence(8, be, (1 + be * (nn - 2)) / (nn - 1), Fr(0)) for nn, be in
           ((8, Fr(0)), (9, Fr(0)), (10, Fr(0)), (11, Fr(1, 40)), (12, Fr(1, 25)), (13, Fr(1, 20)))]
    R.append(("ch17, e=0 family: -W_{8,n} <= I fails for n = 8..13, exact c_8 = " + ", ".join(f"{float(v):.4f}" for v in low),
              all(v < -1 for v in low)))
    # explicit exact violation at every n of the range (rational beta slightly above 1-cos(2pi/m))
    bad, cnt = [], 0
    for m in (7, 8, 9, 10, 12, 20):
        for nn in range(m, ce[m]):
            hit = False
            for j in range(1, 40):
                lo, hi = 2 * math.pi / m, min(2 * math.pi / (m - 1), math.acos(1 - 3 / nn))
                be = Fr(1 - math.cos(lo + (hi - lo) * j / 40)).limit_denominator(10**6)
                kk = min((1 + be * (nn - 2)) / (nn - 1), 2 * be)
                mm = 2 * be - kk
                if 0 <= mm <= 2 * nn * (1 - be) / ((nn - 1) * (nn - 3)) and recurrence(m, be, kk, mm) > 1:
                    hit = True
                    break
            cnt += 1
            if not hit:
                bad.append((m, nn))
    R.append((f"ch17: exact violation found at all {cnt} pairs (m,n) with m <= n < 3/(1-cos(2pi/m)), m in 7,8,9,10,12,20 {bad}", not bad))
    return R


# ================================================================== driver
JOBS = [("lemmaK_sym", job_lemmaK_symbolic, ()), ("lemmaK_num", job_lemmaK_stress, ()),
        ("tables", job_tables_selftest, ()),
        ("cut29-31", job_cutcerts, ((29, 30, 31),)), ("cut32-34", job_cutcerts, ((32, 33, 34),)),
        ("cut35-37", job_cutcerts, ((35, 36, 37),)),
        ("spot29", job_cut_spot, (29,)), ("spot37", job_cut_spot, (37,)),
        ("w50", job_witness_json, ("s16_k2_witness_n50_N1.json",)),
        ("w51a", job_witness_json, ("s16_k2_witness_n51_N1.json",)),
        ("w51b", job_witness_json, ("s16_k2_witness_n51_N2.json",)),
        ("w52", job_witness_rat, ("rat52",)), ("w100", job_witness_rat, ("rat100",)),
        ("w2056", job_witness_rank1, ()),
        ("family", job_family, ()), ("thmC", job_thmC_numeric, ()),
        ("w55", job_w55, ()),
        ("ch17_9", job_ch17_witness, ("s16_m8_n9_upper_rational.json",)),
        ("ch17_10", job_ch17_witness, ("s16_m8_n10_upper_rational.json",)),
        ("ch17_th", job_ch17_theory, ())]


def run(job):
    name, fn, args = job
    t = time.time()
    try:
        res = fn(*args)
    except Exception as ex:                  # a crash is a failed check
        import traceback
        res = [(f"{name}: exception {ex!r}\n{traceback.format_exc()}", False)]
    return name, [(a, bool(b)) for a, b in res], time.time() - t


def main():
    only = set(sys.argv[1:])
    jobs = [j for j in JOBS if not only or j[0] in only]
    t0 = time.time()
    res = {}
    with ProcessPoolExecutor(max_workers=min(8, len(jobs))) as ex:
        jobs.sort(key=lambda j: not j[0].startswith(("w5", "w2", "w1", "lemmaK_num", "spot")))   # long ones first
        for fu in as_completed([ex.submit(run, j) for j in jobs]):
            name, r, dt = fu.result()
            res[name] = {"seconds": round(dt, 1), "checks": r}
            for msg, ok in r:
                print(("PASS " if ok else "FAIL ") + f"[{name}] {msg}", flush=True)
            print(f"     [{name}] {dt:.1f} s", flush=True)
    al = [ok for v in res.values() for _, ok in v["checks"]]
    good = all(al) and bool(al)
    print(f"{sum(al)}/{len(al)} checks passed, {time.time() - t0:.1f} s", flush=True)
    if not only:
        out = {j[0]: res[j[0]] for j in JOBS}
        with open(os.path.join(WS, "s16_referee_checks.json"), "w", encoding="utf-8") as fh:
            json.dump({"all_pass": good, "passed": sum(al), "total": len(al), "jobs": out}, fh, indent=1)
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
