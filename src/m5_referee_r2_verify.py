"""Referee 2 (m = 5): independent exact verifier. Imports no project code.

Usage:  python src/m5_referee_r2_verify.py            run all parts, write the log
        python src/m5_referee_r2_verify.py PART       run one part on stdout
Parts: literal6 literal7 literal8 symbolicU symbolicL ldlt pivots n5 zhong numeric

The sum of squares is expanded from the L D L^T data only.  The Gram matrices G are read
only by the part `ldlt`, which checks L D L^T = G.
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import json
import re
import subprocess
import sys
import time
from fractions import Fraction as Fr
from itertools import permutations, product

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LDLT = os.path.join(ROOT, "workspace", "m5_ldlt_exact.json")
CERT = os.path.join(ROOT, "workspace", "m5_certificate_exact.json")
LOG = os.path.join(ROOT, "workspace", "logs", "m5_referee_r2_verify.log")
EPS = {"U": 1, "L": -1}
FAIL = []
TAMPER = {}                 # (block, r) -> increment added to that pivot; controls only


def say(*a):
    print(*a, flush=True)


def check(name, ok):
    say(("PASS  " if ok else "FAIL  ") + name)
    if not ok:
        FAIL.append(name)


# ---------------------------------------------------------------- exact parsing
def parse(text, n, const):
    """Evaluate a rational expression in n exactly; integer literals go through const."""
    assert re.fullmatch(r"[n0-9+\-*/() ]+", text), text
    code = re.sub(r"(?<![\d*])(\d+)|(?<=\*\*)(\d+)|(?<=[^*]\*)(\d+)",
                  lambda m: m.group(0) if m.group(2) else "C(%s)" % m.group(0), text)
    return eval(code, {"__builtins__": {}}, {"n": n, "C": const})


def at(n):
    return lambda t: Fr(parse(t, Fr(n), Fr))


def field():
    from sympy import QQ
    from sympy.polys.fields import field as mk
    K, x = mk("n", QQ)
    return K, x


# ---------------------------------------------------------------- squares from LDL^T
def squares(sign, block, conv):
    """[(d_r, {type: coefficient})]: the r-th square uses g_r = sum_i L[i][r] e_{perm[i]}."""
    b = json.load(open(LDLT, encoding="utf-8"))[sign][block]
    m = len(b["types"])
    assert sorted(b["perm"]) == list(range(m)) and len(b["D_full"]) == m
    out = []
    for r in range(m):
        d = conv(b["D_full"][r]) + TAMPER.get((block, r), 0)
        if d == 0:
            continue
        col = {b["types"][b["perm"][i]]: conv(b["L_full"][i][r]) for i in range(m)}
        out.append((d, {t: v for t, v in col.items() if v != 0}))
    return out


# ================================================================ PART literal
def lin(terms):
    """sum of coefficient * polynomial, polynomials are {word: coefficient}."""
    out = {}
    for c, p in terms:
        for w, v in p.items():
            out[w] = out.get(w, 0) + c * v
    return out


def add_square(acc, coef, g, k, n):
    """acc += coef * g^* A_k g, with A_0 = 1 - A_1 - ... - A_n substituted."""
    items = [(w, v) for w, v in g.items() if v != 0]
    mids = [((k,), 1)] if k else [((), 1)] + [((i,), -1) for i in range(1, n + 1)]
    for u, a in items:
        left, ca = u[::-1], coef * a
        for v, b in items:
            cab = ca * b
            for mid, sg in mids:
                w = left + mid + v
                acc[w] = acc.get(w, 0) + sg * cab


def e_words(t, k, O, x=None):
    """The sum of words of type t; x fixed for the standard blocks, y summed over O minus x."""
    if t == "":
        return {(): 1}
    if t == "a":
        return {(a,): 1 for a in O}
    if t == "1a":
        return {(k, a): 1 for a in O}
    if t == "a1":
        return {(a, k): 1 for a in O}
    if t == "ab":
        return {(a, b): 1 for a in O for b in O if a != b}
    if t == "x":
        return {(x,): 1}
    if t == "1x":
        return {(k, x): 1}
    if t == "x1":
        return {(x, k): 1}
    if t == "xy":
        return {(x, y): 1 for y in O if y != x}
    if t == "yx":
        return {(y, x): 1 for y in O if y != x}
    raise ValueError(t)


def literal_rhs(sign, n):
    conv = at(n)
    acc = {}
    for k in range(n + 1):
        O = [i for i in range(1, n + 1) if i != k]
        N = len(O)
        wk = Fr(1) if k == 0 else Fr(1, n)
        pre = "A0_" if k == 0 else "A1_"
        for d, col in squares(sign, pre + "triv", conv):
            add_square(acc, wk * d, lin([(c, e_words(t, k, O)) for t, c in col.items()]), k, n)
        for d, col in squares(sign, pre + "std", conv):
            g = {x: lin([(c, e_words(t, k, O, x)) for t, c in col.items()]) for x in O}
            mean = lin([(Fr(1, N), g[x]) for x in O])
            for x in O:
                add_square(acc, wk * d / (N - 1), lin([(1, g[x]), (-1, mean)]), k, n)
        for d, col in squares(sign, pre + "sym2", conv):
            q = wk * d * col["sym2"] ** 2 / (N * (N - 1) * (N - 2) * (N - 3))
            loc = {}
            for x, y, z, w in permutations(O, 4):
                f = {}
                for (a, sa), (b, sb) in product(((x, 1), (z, -1)), ((y, 1), (w, -1))):
                    f[a, b] = f.get((a, b), 0) + sa * sb
                    f[b, a] = f.get((b, a), 0) + sa * sb
                for (a, b), c1 in f.items():
                    for v, c2 in f.items():
                        loc[(b, a), v] = loc.get(((b, a), v), 0) + c1 * c2
            mids = [((k,), 1)] if k else [((), 1)] + [((i,), -1) for i in range(1, n + 1)]
            for (u, v), c in loc.items():
                for mid, sg in mids:
                    acc[u + mid + v] = acc.get(u + mid + v, 0) + sg * q * c
    return {w: c for w, c in acc.items() if c != 0}


def literal_target(sign, n):
    t = {(): Fr(n * (n - 1) * (n - 2) * (n - 3) * (n - 4), n**5)}
    for w in permutations(range(1, n + 1), 5):
        t[w] = Fr(-EPS[sign])
    return t


def part_literal(n):
    for sign in "UL":
        rhs = literal_rhs(sign, n)
        tgt = literal_target(sign, n)
        check(f"literal free-algebra expansion of sum d g^* A_k g, n={n}, {sign}5: "
              f"{len(tgt)} nonzero words, equal to c - eps S_5", rhs == tgt)
    if n == 6:
        TAMPER["A0_triv", 1] = Fr(1, 10**6)
        check("control: pivot perturbed by 1e-6 breaks the identity",
              literal_rhs("U", 6) != literal_target("U", 6))
        TAMPER.clear()
        check("control: U data with the L target fails", literal_rhs("U", 6) != literal_target("L", 6))


# ================================================================ PART symbolic
def patterns(maxlen):
    """Words up to renaming of letters, as restricted growth strings on 1, 2, ..."""
    out = [()]
    level = [()]
    for _ in range(maxlen):
        level = [w + (c,) for w in level for c in range(1, max(w, default=0) + 2)]
        out += level
    return out


def kind(u, k):
    """Type of a word u of length <= 2 relative to the middle letter k (k=0: none)."""
    if len(u) == 0:
        return "0"
    if len(u) == 1:
        return "a" if u[0] != k else None
    a, b = u
    if a == b:
        return None
    return "1a" if a == k else "a1" if b == k else "ab"


class Form:
    """B_k(p, q): coefficient of p^* (.) q in the middle form, over a field containing n."""

    def __init__(self, sign, k0, n, conv):
        pre = "A0_" if k0 else "A1_"
        self.N = n if k0 else n - 1
        self.triv = squares(sign, pre + "triv", conv)
        self.std = squares(sign, pre + "std", conv)
        ((q, col),) = squares(sign, pre + "sym2", conv)
        self.q = q * col["sym2"] ** 2
        self.cache = {}

    def g(self, col, u, k):
        t = kind(u, k)
        return col.get("" if t == "0" else t, 0) if t else 0

    def h(self, col, u, k, x):
        """Coefficient of u in h_r(x); x = None stands for an x not occurring in u."""
        t = kind(u, k)
        N = self.N
        if t in (None, "0"):
            return 0
        if t == "a":
            return col.get("x", 0) * ((u[0] == x) - 1 / N)
        if t == "1a":
            return col.get("1x", 0) * ((u[1] == x) - 1 / N)
        if t == "a1":
            return col.get("x1", 0) * ((u[0] == x) - 1 / N)
        return (col.get("xy", 0) * ((u[0] == x) - 1 / N)
                + col.get("yx", 0) * ((u[1] == x) - 1 / N))

    def __call__(self, p, q, k):
        ren = {k: 0} if k else {}
        for c in p + q:
            ren.setdefault(c, len(ren) + (0 if k else 1))
        key = (tuple(ren[c] for c in p), tuple(ren[c] for c in q))
        if key not in self.cache:
            self.cache[key] = self.value(p, q, k)
        return self.cache[key]

    def value(self, p, q, k):
        N = self.N
        tot = 0 * N
        for d, col in self.triv:
            a = self.g(col, p, k)
            if a != 0:
                tot += d * a * self.g(col, q, k)
        letters = sorted(set(p + q) - {k})
        for d, col in self.std:
            s = 0 * N
            for x in letters:
                s += self.h(col, p, k, x) * self.h(col, q, k, x)
            s += (N - len(letters)) * self.h(col, p, k, None) * self.h(col, q, k, None)
            tot += d * s / (N - 1)
        if kind(p, k) == "ab" and kind(q, k) == "ab":
            # distinct quadruples (x,y,z,w): assign the named letters to slots or to no slot
            s = 0 * N
            for slots in product((None, 0, 1, 2, 3), repeat=len(letters)):
                used = [j for j in slots if j is not None]
                if len(set(used)) < len(used):
                    continue
                pos = dict(zip(letters, slots))
                s1 = {c: (pos[c] == 0) - (pos[c] == 2) for c in letters}
                s2 = {c: (pos[c] == 1) - (pos[c] == 3) for c in letters}
                f = [s1[u[0]] * s2[u[1]] + s2[u[0]] * s1[u[1]] for u in (p, q)]
                if f[0] * f[1] == 0:
                    continue
                cnt = 1 + 0 * N
                for j in range(4 - len(used)):
                    cnt = cnt * (N - len(letters) - j)
                s += f[0] * f[1] * cnt
            tot += self.q * s / (N * (N - 1) * (N - 2) * (N - 3))
        return tot


def coefficient(w, B0, B1, n):
    """Coefficient of the word w in sum_k w_k (middle form with A_k), A_0 = 1 - sum A_i."""
    tot = 0 * n
    for i in range(len(w) + 1):
        p, q = w[:i][::-1], w[i:]
        if len(p) <= 2 and len(q) <= 2:
            tot += B0(p, q, 0)
    for i in range(len(w)):
        p, k, q = w[:i][::-1], w[i], w[i + 1:]
        if len(p) <= 2 and len(q) <= 2:
            tot += B1(p, q, k) / n - B0(p, q, 0)
    return tot


def target(w, sign, n):
    if w == ():
        return (n - 1) * (n - 2) * (n - 3) * (n - 4) / n**4
    return -EPS[sign] if len(w) == 5 and len(set(w)) == 5 else 0


def part_symbolic(sign):
    K, x = field()
    pats = patterns(5)
    check("76 word patterns of length <= 5", len(pats) == 76)
    conv = lambda t: K(parse(t, x, K))
    B0, B1 = Form(sign, True, x, conv), Form(sign, False, x, conv)
    bad = [w for w in pats if coefficient(w, B0, B1, x) - target(w, sign, x) != 0]
    check(f"{sign}5: coefficient of every word pattern in the direct LDL^T sum equals the "
          f"target as an element of Q(n) ({len(pats) - len(bad)}/{len(pats)})", not bad)
    # Controls on non-cancelling data: perturb one pivot in each block.  Both algorithms must
    # then give the same wrong coefficients.
    agree = detect = 0
    todo = [(b, r) for b, r in (("A0_triv", 1), ("A0_std", 1), ("A0_sym2", 0), ("A1_triv", 3),
                                ("A1_std", 2), ("A1_sym2", 0))]
    for key in todo:
        TAMPER[key] = Fr(1, 7)
        lit = literal_rhs(sign, 6)
        f0, f1 = Form(sign, True, Fr(6), at(6)), Form(sign, False, Fr(6), at(6))
        co = {w: coefficient(w, f0, f1, Fr(6)) for w in pats}
        agree += all(co[w] == lit.get(w, 0) for w in pats)
        detect += any(co[w] != target(w, sign, Fr(6)) for w in pats)
        TAMPER.clear()
    check(f"control: with one pivot per block perturbed, pattern and literal algorithms agree "
          f"({agree}/6) and both detect the error ({detect}/6)", agree == detect == 6)


# ================================================================ PART ldlt, pivots
def part_ldlt():
    K, x = field()
    conv = lambda t: K(parse(t, x, K))
    led = json.load(open(LDLT, encoding="utf-8"))
    cer = json.load(open(CERT, encoding="utf-8"))["gram"]
    for sign in "UL":
        check(f"{sign}: same block names", set(led[sign]) == set(cer[sign]) and len(cer[sign]) == 6)
        for b, e in led[sign].items():
            G = [[conv(t) for t in r] for r in cer[sign][b]["gram"]]
            L = [[conv(t) for t in r] for r in e["L_full"]]
            D = [conv(t) for t in e["D_full"]]
            p, m = e["perm"], len(D)
            ok = e["types"] == cer[sign][b]["types"]
            ok &= all(L[i][i] == 1 and all(L[i][j] == 0 for j in range(i + 1, m)) for i in range(m))
            for i in range(m):
                for j in range(m):
                    ok &= sum((L[i][r] * D[r] * L[j][r] for r in range(m)), K(0)) == G[p[i]][p[j]]
            check(f"{sign} {b}: L unit lower triangular and L D L^T = G over Q(n), size {m}", ok)


def shifted(poly):
    """Integer coefficients in s = n - 6, highest degree first (Horner / Taylor shift)."""
    c = [Fr(int(q.numerator), int(q.denominator)) for q in poly]
    m = len(c)
    for i in range(m - 1):
        for j in range(1, m - i):
            c[j] += 6 * c[j - 1]
    return c


def dense(p):
    deg = max((m[0] for m in p), default=0)
    return [p.get((i,), 0) for i in range(deg, -1, -1)]


def part_pivots():
    K, x = field()
    from sympy import QQ
    led = json.load(open(LDLT, encoding="utf-8"))

    def numden(t):
        f = K(parse(t, x, K))
        return [shifted([QQ(c) for c in dense(dict(q))]) for q in (f.numer, f.denom)]

    def good(c):
        return c[-1] > 0 and min(c) >= 0

    nz = zero = 0
    exceptions = []
    listed = True
    minconst = None
    lpoles = []
    at5 = []
    for sign in "UL":
        for b, e in led[sign].items():
            i_nz = 0
            for r, t in enumerate(e["D_full"]):
                num, den = numden(t)
                if num == [0]:
                    zero += 1
                    continue
                if den[-1] < 0:
                    num, den = [-c for c in num], [-c for c in den]
                nz += 1
                if not (good(num) and good(den)):
                    exceptions.append((sign, b, r))
                v = num[-1] / den[-1]
                minconst = v if minconst is None else min(minconst, v)
                jn, jd = e["pivot_num_coeffs_s"][i_nz], e["pivot_den_coeffs_s"][i_nz]
                i_nz += 1
                listed &= good(jn) and good(jd)
                listed &= len(jn) == len(num) and len(jd) == len(den)
                listed &= all(a * jd[0] * num[0] == c * jn[0] * jd[0] for a, c in zip(jn, num))
                listed &= all(a * den[0] == c * jd[0] for a, c in zip(jd, den))
                listed &= Fr(jn[0], jd[0]) == num[0] / den[0]
                say(f"  {sign} {b:8s} pivot {r}: deg {len(num)-1}/{len(den)-1}, "
                    f"value at n=6: {v} = {float(v):.6g}")
                try:
                    if at(5)(t) < 0:
                        at5.append((sign, b, r))
                except ZeroDivisionError:
                    pass
            for row in e["L_full"]:
                for t in row:
                    den = numden(t)[1]
                    if not (good(den) or good([-c for c in den])):
                        lpoles.append((sign, b, t))
    check(f"29 nonzero pivots, 3 identically zero (found {nz}, {zero})", (nz, zero) == (29, 3))
    check("all 29 numerators and 29 denominators: coefficients in s = n-6 all >= 0, constant "
          f"term > 0 (exceptions: {exceptions})", not exceptions)
    check("coefficient lists stored in the JSON are the same polynomials", listed)
    check("no denominator of an L entry vanishes for real n >= 6", not lpoles)
    say(f"  smallest pivot value at n = 6: {minconst}")
    check(f"control: some pivots of each sign are negative at n = 5: {at5}",
          {a[0] for a in at5} == {"U", "L"})


# ================================================================ PART n5
V = [((-3, -2), (-2, 1)), ((2, -3), (2, -1)), ((1, -1), (3, 3)), ((-2, -3), (2, 1)),
     ((-1, -2), (-2, 3))]                                          # blueprint, section 4


def gm(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def ga(*z):
    return (sum(c[0] for c in z), sum(c[1] for c in z))


def conj(a):
    return (a[0], -a[1])


def mm(X, Y):
    m = len(X)
    return [[ga(*(gm(X[i][l], Y[l][j]) for l in range(m))) for j in range(m)] for i in range(m)]


def msum(Ms):
    m = len(Ms[0])
    return [[ga(*(M[i][j] for M in Ms)) for j in range(m)] for i in range(m)]


def literal_S5(A):
    m = len(A[0])
    S = [[(0, 0)] * m for _ in range(m)]
    cnt = 0
    for p in permutations(range(5)):
        P = A[p[0]]
        for i in p[1:]:
            P = mm(P, A[i])
        S = [[ga(S[i][j], P[i][j]) for j in range(m)] for i in range(m)]
        cnt += 1
    assert cnt == 120
    return S


def apply(S, w):
    return [ga(*(gm(S[i][j], w[j]) for j in range(len(w)))) for i in range(len(w))]


def nsq(w):
    return sum(a * a + b * b for a, b in w)


def quad(S, w):
    return ga(*(gm(conj(a), b) for a, b in zip(w, apply(S, w))))


def part_n5():
    A = [[[gm(v[i], conj(v[j])) for j in range(2)] for i in range(2)] for v in V]
    for i, M in enumerate(A):
        say(f"  A_{i+1} = {M}")
    herm = all(M[i][j] == conj(M[j][i]) for M in A for i in range(2) for j in range(2))
    psd = all(M[0][0][0] > 0 and M[1][1][0] > 0
              and ga(gm(M[0][0], M[1][1]), gm((-1, 0), gm(M[0][1], M[1][0]))) == (0, 0) for M in A)
    check("A_i = v_i v_i^* Hermitian, positive diagonal, determinant 0 (so PSD)", herm and psd)
    check("A_1 + ... + A_5 = 46 I", msum(A) == [[(46, 0), (0, 0)], [(0, 0), (46, 0)]])
    S = literal_S5(A)
    say("  S_5 =", S)
    check("literal 120-permutation S_5 equals blueprint section 4 entry for entry",
          S == [[(-7615392, 0), (-311296, -289376)], [(-311296, 289376), (-7700128, 0)]])
    R = Fr(120 * 46**5, 5**5)                       # ineq at n = 5  <=>  ||S_5|| <= R
    say(f"  R = 120 (46/5)^5 = {R} = {float(R):.4f}")

    def report(w):
        Q, N2 = quad(S, w), nsq(w)
        T2 = nsq(apply(S, w))
        ray, nrm = -Q[0] > R * N2, T2 > R * R * N2
        say(f"  w={w}: w*S5w={Q}, |w|^2={N2}, Rayleigh ratio {float(-Q[0]/(R*N2)):.6f} "
            f"{'VIOLATES' if ray else 'no'}; |S5 w|^2={T2}, norm ratio "
            f"{float(Fr(T2)/(R*R*N2))**0.5:.6f} {'VIOLATES' if nrm else 'no'}")
        return ray, nrm

    e0, e1 = report([(1, 0), (0, 0)]), report([(0, 0), (1, 0)])
    check("w = (1,0) and w = (0,1) do NOT witness a violation, by either test",
          not any(e0 + e1))
    check("w = (1,1) witnesses strict violation by both tests", all(report([(1, 0), (1, 0)])))
    check("w = (i,1) (Referee 1) also does", all(report([(0, 1), (1, 0)])))
    w = [(1, 0), (1, 0)]
    check("w=(1,1): w* S_5 w = -15938112 and 7969056 * 3125 = 24903300000 > 24715557120 = 120*46^5",
          quad(S, w) == (-15938112, 0) and 15938112 == 2 * 7969056
          and 7969056 * 3125 == 24903300000 and 120 * 46**5 == 24715557120 < 24903300000)
    box = range(-3, 4)
    best = {}
    for a, b, c, d in product(box, repeat=4):
        w = [(a, b), (c, d)]
        N2 = nsq(w)
        if N2 and N2 <= 20:
            best[N2] = max(best.get(N2, (Fr(-9), None)), (Fr(-quad(S, w)[0], N2) / R, w))
    top = Fr(0)
    for N2 in sorted(best):
        if best[N2][0] > top:
            top = best[N2][0]
            say(f"  new best over Gaussian vectors, |w|^2={N2}: w={best[N2][1]} ratio {float(top):.6f}")
    # a real symmetric counterexample in dimension 4 by realification
    Rl = [[[(M[i % 2][j % 2][0] if i // 2 == j // 2 else
             (1 if i // 2 else -1) * M[i % 2][j % 2][1], 0) for j in range(4)]
           for i in range(4)] for M in A]
    SR = literal_S5(Rl)
    wr = [(1, 0), (1, 0), (0, 0), (0, 0)]
    check("real symmetric 4x4 version: sum = 46 I_4, symmetric, w = (1,1,0,0) violates",
          msum(Rl) == [[(46 * (i == j), 0) for j in range(4)] for i in range(4)]
          and all(M[i][j] == M[j][i] for M in Rl for i in range(4) for j in range(4))
          and quad(SR, wr) == (-15938112, 0))


# ================================================================ PART zhong
def part_zhong():
    """Scope of arXiv:2610.04874 at m = 5 (floating point; not used in any proof)."""
    import math
    import numpy as np
    m, d = 5, 3
    say(f"  Theorem 'both': n >= 2*ceil(m/2)^2 = {2*d*d}; Theorem 'low': n >= 4m^2 = {4*m*m}")
    first = next(n for n in range(5, 100) if n * math.sin(math.pi / (2 * m))**2 >= d - 1)
    say(f"  Theorem 'm3': first n with n sin^2(pi/10) >= 2 is {first}")
    check("thresholds 18, 21, 100", (2 * d * d, first, 4 * m * m) == (18, 21, 100))
    eps = [1 / (2 * m) if j in (0, m) else 1 / m for j in range(m + 1)]
    ok = []
    for n in range(6, 31):
        lo = 0.0
        for k in range(1, d + 1):
            for par in (0, 1):
                M = np.zeros((d - k + 1,) * 2)
                for j in range(par, m + 1, 2):
                    t = math.cos(j * math.pi / m)
                    a, b, f = n * (1 - t) / 2, n * (1 + t) / 2, 1.0
                    for i in range(k):
                        f *= (a - i) * (b - i)
                    for i in range(2 * k):
                        f /= n - i
                    p = np.array([t**i for i in range(d - k + 1)])
                    M += eps[j] * f * np.outer(p, p)
                lo = min(lo, np.linalg.eigvalsh(M)[0])
        if lo > -1e-12:
            ok.append(n)
        elif n <= 11:
            say(f"  sufficient condition (tar) at n={n}: smallest eigenvalue {lo:.3e}")
    say(f"  condition (tar) holds numerically for n in {ok}")
    check("(tar) fails for n = 6..10 and holds for n = 11..30 (floating point)",
          ok == list(range(11, 31)))


# ================================================================ PART numeric
def part_numeric():
    """Theorem tested directly on random complex PSD tuples, literal sums for n = 6."""
    import numpy as np
    rng = np.random.default_rng(20261221)
    worst = 0.0
    for trial in range(60):
        n, d = 6, 1 + trial % 4
        r = 1 + trial % 2
        X = rng.normal(size=(n, d, r)) + 1j * rng.normal(size=(n, d, r))
        A = X @ X.conj().transpose(0, 2, 1)
        # sum over injective 5-tuples by dynamic programming over subsets
        lay = {0: np.eye(d, dtype=complex)}
        for _ in range(5):
            nxt = {}
            for mask, P in lay.items():
                for i in range(n):
                    if not mask >> i & 1:
                        nxt[mask | 1 << i] = nxt.get(mask | 1 << i, 0) + P @ A[i]
            lay = nxt
        S = sum(lay.values())
        lhs = np.linalg.norm(S / 720, 2)
        rhs = np.linalg.norm(np.linalg.matrix_power(A.sum(0) / n, 5), 2)
        worst = max(worst, lhs / rhs)
    check(f"60 random tuples at n=6, d<=4: max lhs/rhs = {worst:.6f} <= 1", worst <= 1 + 1e-12)


PARTS = {"literal6": lambda: part_literal(6), "literal7": lambda: part_literal(7),
         "literal8": lambda: part_literal(8), "symbolicU": lambda: part_symbolic("U"),
         "symbolicL": lambda: part_symbolic("L"), "ldlt": part_ldlt, "pivots": part_pivots,
         "n5": part_n5, "zhong": part_zhong, "numeric": part_numeric}


def main():
    t0 = time.time()
    if len(sys.argv) > 1:
        PARTS[sys.argv[1]]()
        say(f"[{sys.argv[1]}] {len(FAIL)} failures, {time.time() - t0:.1f} s")
        sys.exit(1 if FAIL else 0)
    procs = [(p, subprocess.Popen([sys.executable, os.path.abspath(__file__), p], text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)) for p in PARTS]
    bad, npass, lines = [], 0, []
    for p, pr in procs:
        try:
            out, _ = pr.communicate(timeout=max(1, 58 - (time.time() - t0)))
        except subprocess.TimeoutExpired:
            pr.kill()
            out = (pr.communicate()[0] or "") + "FAIL  TIMEOUT\n"
        npass += len(re.findall(r"^PASS", out, re.M))
        if pr.returncode != 0:
            bad.append(p)
        lines.append(f"===== {p} (exit {pr.returncode})\n{out}")
        say(lines[-1])
    lines.append(f"TOTAL: {npass} checks passed, failing parts: {bad}, {time.time() - t0:.1f} s")
    say(lines[-1])
    with open(LOG, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
