"""Hostile referee, round 1: zero-trust verifier for the m=4 Recht-Re certificate.

Inputs : workspace/certificate_exact.json, workspace/step1_proof_blueprint.md (formulas only).
Shares no code with any other file in src/.  Exact arithmetic everywhere except part `num`.

  python src/referee_r1_verify.py            run all parts concurrently, write the log
  python src/referee_r1_verify.py PART       run one part in this process

Parts: static  JSON == blueprint, denominators, n=4 edge case
       symb    identity for symbolic n, all set-partition patterns (matching calculus) + mutation controls
       interp  same identity by a different local-coefficient evaluator + rigorous degree bound
       freeN   brute-force expansion in Q<A_1..A_n>, N = 4..7
       ldl     exact P^T G P = L D L^T over Q(n), positivity for n >= 4, writes ldlt_exact.json
       num     random complex Hermitian tests of identity / summand positivity / norm bound
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import ast
import itertools
import json
import math
import re
import subprocess
import sys
import time
from fractions import Fraction as Fr

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WS = os.path.join(ROOT, "workspace")
PARTS = ["static", "symb", "interp", "free4", "free5", "free6", "free7", "ldl", "num"]
SIGN = {"U": 1, "L": -1}
TRIV0, STD0 = ["", "ab"], ["xy", "yx"]
TRIV1, STD1 = ["", "a", "1a", "a1", "ab"], ["x", "1x", "x1", "xy", "yx"]
TYPES = {"A0_triv": TRIV0, "A0_std": STD0, "A0_sym2": ["sym2"],
         "A1_triv": TRIV1, "A1_std": STD1, "A1_sym2": ["sym2"]}


def say(*a):
    print(*a, flush=True)


def need(cond, msg):
    if not cond:
        say("FAIL:", msg)
        sys.exit(1)
    say("  ok:", msg)


def ev(src, n, num):
    """Evaluate a certificate string in any commutative ring; every int literal goes through num()."""
    def go(t):
        if isinstance(t, ast.Constant) and type(t.value) is int:
            return num(t.value)
        if isinstance(t, ast.Name) and t.id == "n":
            return n
        if isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.USub):
            return -go(t.operand)
        if isinstance(t, ast.BinOp):
            if isinstance(t.op, ast.Pow):
                return go(t.left) ** t.right.value
            a, b = go(t.left), go(t.right)
            if isinstance(t.op, ast.Add):
                return a + b
            if isinstance(t.op, ast.Sub):
                return a - b
            if isinstance(t.op, ast.Mult):
                return a * b
            if isinstance(t.op, ast.Div):
                return a / b
        raise ValueError(ast.dump(t))
    return go(ast.parse(src, mode="eval").body)


def load():
    with open(os.path.join(WS, "certificate_exact.json"), encoding="utf-8") as f:
        c = json.load(f)
    assert sorted(c) == sorted(s + ":" + b for s in SIGN for b in TYPES)
    for key, v in c.items():
        t = TYPES[key[2:]]
        assert v["types"] == t and len(v["gram"]) == len(t) and all(len(r) == len(t) for r in v["gram"])
    return c


def grams(c, sign, n, num=Fr):
    return {b: [[ev(e, n, num) for e in r] for r in c[sign + ":" + b]["gram"]] for b in TYPES}


def Qn():
    from sympy import QQ
    from sympy.polys.fields import field
    return field("n", QQ)


def coeffs(p):
    """Coefficients of a univariate PolyElement, lowest degree first, as Fractions."""
    d = {m[0]: Fr(int(c.numerator), int(c.denominator)) for m, c in p.terms()}
    return [d.get(i, Fr(0)) for i in range(max(d, default=0) + 1)]


def shift(cs, a=4):
    """p(n) -> coefficients of p(s + a)."""
    out = [Fr(0)] * len(cs)
    for i, c in enumerate(cs):
        for j in range(i + 1):
            out[j] += c * math.comb(i, j) * a ** (i - j)
    return out


def ratio(q):
    """Rational function -> (num, den) in s = n-4, coprime integer lists, den leading coeff > 0."""
    a, b = shift(coeffs(q.numer)), shift(coeffs(q.denom))
    m = math.lcm(*[c.denominator for c in a + b])
    a, b = [int(c * m) for c in a], [int(c * m) for c in b]
    g = math.gcd(*(a + b)) * (1 if b[-1] > 0 else -1)
    return [c // g for c in a], [c // g for c in b]


def strictly_pos(cs):
    return all(c >= 0 for c in cs) and cs[0] > 0


def cn(n):
    return n**0 * (n - 1) * (n - 2) * (n - 3) / n**3


# ---------------------------------------------------------------- static
def part_static():
    c = load()
    K, n = Qn()
    md = open(os.path.join(WS, "step1_proof_blueprint.md"), encoding="utf-8").read()
    md = md.split("## 2. The certificate")[1].split("## 3. ")[0]
    seen = 0
    for sec, sign in (("### U4", "U"), ("### L4", "L")):
        body = md.split(sec)[1].split("### ")[0]
        for block in re.split(r"\n\*\*`", body)[1:]:
            name = block.split("`")[0]
            basis = ast.literal_eval(re.search(r"basis `(.*?)`", block).group(1))
            need(basis == TYPES[name], f"{sign}:{name} basis printed in blueprint matches")
            rows = re.findall(r"- row \d+: (.*)", block)
            g = c[f"{sign}:{name}"]["gram"]
            for i, row in enumerate(rows):
                ent = re.findall(r"`(.*?)`", row)
                assert len(rows) == len(basis) and len(ent) == len(basis) - i
                for j, e in enumerate(ent, start=i):
                    x = ev(e, n, K)
                    assert x == ev(g[i][j], n, K) == ev(g[j][i], n, K), (sign, name, i, j)
                    seen += 1
    need(seen == 2 * (3 + 3 + 1 + 15 + 15 + 1), f"all {seen} upper-triangle blueprint formulas == JSON in Q(n); JSON symmetric")
    dens = set()
    for v in c.values():
        for r in v["gram"]:
            for e in r:
                _, d = ratio(ev(e, n, K))
                assert strictly_pos(d), e
                dens.add(tuple(d))
                # also the *unreduced* denominators as printed must not vanish at integers >= 4
                for m in range(4, 60):
                    ev(e, Fr(m), Fr)
    need(True, f"{len(dens)} distinct reduced denominators: coefficients in s=n-4 all >= 0, constant > 0")
    for s in SIGN:
        q0, q1 = (ev(c[f"{s}:{b}"]["gram"][0][0], n, K) for b in ("A0_sym2", "A1_sym2"))
        need(ev(c[f"{s}:A1_sym2"]["gram"][0][0], Fr(4), Fr) == 0, f"{s}: q_1(4) = 0 exactly")
        r1 = q1 / ((n - 1) * (n - 2) * (n - 3) * (n - 4))
        need(strictly_pos(ratio(r1)[1]), f"{s}: q_1/(n-1)_4 reduces to {r1}, pole-free on n >= 4")
        need(strictly_pos(ratio(q0 / (n * (n - 1) * (n - 2) * (n - 3)))[1]), f"{s}: q_0/(n)_4 pole-free on n >= 4 (N_0=4 at n=4, sum present)")
    need(not list(itertools.permutations(range(3), 4)), "n=4, k>=1: no 4 distinct indices in a 3-set, term is an empty sum")
    say("  n=4 weights: 1/(N_0-1)=1/3, 1/(N_1-1)=1/2, 1/N_1=1/3: finite")


# ---------------------------------------------------------------- symbolic matching calculus
# A term is (coefficient, word, vars): the sum of the word over all assignments of PAIRWISE DISTINCT
# values in {1..n} to `vars`.  Merging two such sums = summing over partial matchings of private variables.
TW = {"": "", "a": "a", "1a": "ka", "a1": "ak", "ab": "ab",
      "x": "x", "1x": "kx", "x1": "xk", "xy": "xa", "yx": "ax"}


def matchings(f, g):
    if not f:
        yield {}
        return
    for m in matchings(f[1:], g):
        yield m
        for y in g:
            if y not in m.values():
                yield {**m, f[0]: y}


def canon(word):
    d = {}
    return tuple(d.setdefault(ch, len(d)) for ch in word)


def symbolic(G, n, K, eps, reverse=True, parts=None):
    """Coefficient (in K) of every injective pattern sum in RHS - LHS."""
    tot = {}

    def add(c, word, vars_):
        u = len(set(word))
        for t in range(len(vars_) - u):
            c = c * (n - u - t)
        p = canon(word)
        tot[p] = tot.get(p, K(0)) + c

    def middle(c, left, right, vars_, k0):
        left = left[::-1] if reverse else left
        if not k0:
            add(c, left + "k" + right, vars_)
            return
        add(c, left + right, vars_)                       # A_0 = 1 - sum_j A_j
        for j in vars_:
            add(-c, left + j + right, vars_)
        add(-c, left + "*" + right, vars_ | {"*"})

    def pair(c, wi, wj, shared, k0):
        fi = [ch for ch in wi if ch not in shared]
        wj = "".join(ch if ch in shared else ch.upper() for ch in wj)
        fj = [ch for ch in wj if ch not in shared]
        for m in matchings(fi, fj):
            wl = "".join(m.get(ch, ch) for ch in wi)
            middle(c, wl, wj, set(shared) | set(wl) | set(fj), k0)

    parts = parts or ("triv", "std", "sym2")
    for k0 in (True, False):
        b, w, N, sh = ("A0", K(1), n, "") if k0 else ("A1", 1 / n, n - 1, "k")
        if "triv" in parts:
            T = TYPES[b + "_triv"]
            for i, j in itertools.product(range(len(T)), repeat=2):
                pair(w * G[b + "_triv"][i][j], TW[T[i]], TW[T[j]], sh, k0)
        if "std" in parts:   # sum_x (e_i(x)-mean)^* A (e_j(x)-mean) = sum_x e_i(x)^*A e_j(x) - (1/N) E_i^* A E_j
            T = TYPES[b + "_std"]
            for i, j in itertools.product(range(len(T)), repeat=2):
                g = w * G[b + "_std"][i][j] / (N - 1)
                pair(g, TW[T[i]], TW[T[j]], sh + "x", k0)
                pair(-g / N, TW[T[i]], TW[T[j]], sh, k0)
        if "sym2" in parts:
            q = w * G[b + "_sym2"][0][0] / (N * (N - 1) * (N - 2) * (N - 3))
            f = []
            for (p, s1), (r, s2) in itertools.product((("x", 1), ("z", -1)), (("y", 1), ("w", -1))):
                f += [(s1 * s2, p + r), (s1 * s2, r + p)]
            for (c1, u), (c2, v) in itertools.product(f, f):
                middle(q * (c1 * c2), u, v, set("xyzw" + sh), k0)
    if parts == ("triv", "std", "sym2"):
        tot[()] = tot.get((), K(0)) - cn(n)
        tot[(0, 1, 2, 3)] = tot.get((0, 1, 2, 3), K(0)) + eps
    return tot


def patterns():
    out = [()]
    lay = [()]
    for _ in range(5):
        lay = [p + (j,) for p in lay for j in range(max(p, default=-1) + 2)]
        out += lay
    return out


def part_symb():
    c = load()
    K, n = Qn()
    P = patterns()
    orb = {min(p, canon(p[::-1])) for p in P}
    need(len(P) == 1 + 1 + 2 + 5 + 15 + 52, f"{len(P)} S_n-orbits of words of length <= 5 ({len(orb)} up to reversal)")
    for s, eps in SIGN.items():
        G = grams(c, s, n, K)
        r = symbolic(G, n, K, eps)
        need(set(r) <= set(P) and all(v == 0 for v in r.values()),
             f"{s}: RHS - (c_n - eps S_4) = 0 in Q(n) for all patterns "
             f"({len(r)} patterns occur, {len({min(p, canon(p[::-1])) for p in r})} up to reversal)")
        e = symbolic(G, n, K, eps, parts=("sym2",))
        G1 = dict(G, A0_sym2=[[K(0)]])
        e1 = symbolic(G1, n, K, eps, parts=("sym2",))
        at4 = [v for p, v in e1.items() if len(set(p)) <= 4]
        need(at4 and all(v.denom.evaluate([(0, 4)]) != 0 and v.numer.evaluate([(0, 4)]) == 0 for v in at4),
             f"{s}: at n=4 the k>=1 sym2 part contributes 0 to every realizable pattern")
        need(any(v != 0 for v in e.values()), f"{s}: sym2 part is not identically zero (test not vacuous)")
        # mutation controls: the checker must reject wrong certificates
        bad = {b: [row[:] for row in g] for b, g in G.items()}
        bad["A1_std"][1][2] += K(1) / 1000
        need(any(v != 0 for v in symbolic(bad, n, K, eps).values()), f"{s}: control, perturbed Gram entry rejected")
        need(any(v != 0 for v in symbolic(G, n, K, -eps).values()), f"{s}: control, wrong sign of S_4 rejected")
        need(any(v != 0 for v in symbolic(G, n, K, eps, reverse=False).values()), f"{s}: control, missing adjoint/reversal rejected")


# ---------------------------------------------------------------- interpolation with a local evaluator
def coef_e(t, u, k, x):
    """Coefficient of the word u in e_t (letters in {1..n}\\{k}; k may be None for A_0)."""
    if t == "":
        return int(u == ())
    if t in ("a", "x"):
        return int(len(u) == 1 and u[0] != k and (t == "a" or u[0] == x))
    if len(u) != 2:
        return 0
    p, q = u
    if t in ("1a", "1x"):
        return int(p == k and q != k and (t == "1a" or q == x))
    if t in ("a1", "x1"):
        return int(q == k and p != k and (t == "a1" or p == x))
    if p == q or k in u:
        return 0
    return int(t == "ab" or (t == "xy" and p == x) or (t == "yx" and q == x))


_cache = {}


def sym2_count(N, u, v):
    """sum over distinct x,y,z,w in an N-set of [u]f [v]f, by literal enumeration."""
    import numpy as np
    if len(u) != 2 or len(v) != 2 or u[0] == u[1] or v[0] == v[1]:
        return 0
    key = (N, canon(u + v))
    if key not in _cache:
        r = np.arange(N)
        ax = [r.reshape([-1 if i == j else 1 for i in range(4)]) for j in range(4)]
        d = lambda i, a: (ax[i] == a).astype(np.int64)
        X, Y, Z, W = range(4)
        co = lambda a: (d(X, a[0]) - d(Z, a[0])) * (d(Y, a[1]) - d(W, a[1])) \
            + (d(Y, a[0]) - d(W, a[0])) * (d(X, a[1]) - d(Z, a[1]))
        mask = np.ones((N,) * 4, dtype=bool)
        for i, j in itertools.combinations(range(4), 2):
            mask &= ax[i] != ax[j]
        a = key[1]
        _cache[key] = int((co(a[:2]) * co(a[2:]) * mask).sum())
    return _cache[key]


def local(G, nn, w, eps):
    """Coefficient of the concrete word w (letters 0..b-1) in RHS - LHS at integer n = nn."""
    tot = Fr(0)

    def quad(b, u, v, k, N):       # [u]^* , [v] : left factor is e_i^*, so read u reversed
        ur, O = u[::-1], [x for x in range(nn) if x != k]
        T, g, out = TYPES[b + "_triv"], G[b + "_triv"], Fr(0)
        for i, j in itertools.product(range(len(T)), repeat=2):
            if coef_e(T[i], ur, k, None) and coef_e(T[j], v, k, None):
                out += g[i][j]
        T, g = TYPES[b + "_std"], G[b + "_std"]
        cu = [[coef_e(t, ur, k, x) for x in O] for t in T]
        cv = [[coef_e(t, v, k, x) for x in O] for t in T]
        for i, j in itertools.product(range(len(T)), repeat=2):
            si, sj = sum(cu[i]), sum(cv[j])
            if si and sj:
                out += g[i][j] * (sum(a * c for a, c in zip(cu[i], cv[j])) - Fr(si * sj, N)) / (N - 1)
        if N >= 4 and k not in u + v:
            out += G[b + "_sym2"][0][0] * sym2_count(N, ur, v) / (N * (N - 1) * (N - 2) * (N - 3))
        return out

    for p in range(len(w) + 1):
        tot += quad("A0", w[:p], w[p:], None, nn)
    for p in range(len(w)):
        tot -= quad("A0", w[:p], w[p + 1:], None, nn)
        tot += quad("A1", w[:p], w[p + 1:], w[p], nn - 1) / nn
    if w == ():
        tot -= cn(Fr(nn))
    if len(w) == 4 == len(set(w)):
        tot += eps
    return tot


def degree_bound(G, n):
    """Common denominator L(n) of all summands and D with deg(L * coefficient) <= D."""
    from sympy import lcm as plcm
    w, one = 1 / n, n**0
    items = [(cn(n), 0), (one, 0)]
    f4 = lambda N: N * (N - 1) * (N - 2) * (N - 3)
    for b, wt, N in (("A0", one, n), ("A1", w, n - 1)):
        items += [(wt * e, 0) for r in G[b + "_triv"] for e in r]
        for r in G[b + "_std"]:
            for e in r:
                items += [(wt * e / (N - 1), 1), (wt * e / (N - 1) / N, 0)]
        items.append((wt * G[b + "_sym2"][0][0] / f4(N), 4))
    L = one.numer
    for q, _ in items:
        L = L.lcm(q.denom)
    D = max(q.numer.degree() + c + L.degree() - q.denom.degree() for q, c in items if q != 0)
    return L, D


def part_interp():
    c = load()
    K, n = Qn()
    P = patterns()
    for s, eps in SIGN.items():
        L, D = degree_bound(grams(c, s, n, K), n)
        say(f"  {s}: common denominator L = {L.factor_list()[1]}, deg(L*coeff) <= D = {D}")
        pts = range(5, 5 + D + 1)
        need(all(L.evaluate([(0, m)]) != 0 for m in pts), f"{s}: L nonzero at n = 5..{pts[-1]}")
        for m in pts:
            g = grams(c, s, Fr(m))
            for p in P:
                assert local(g, m, p, eps) == 0, (s, m, p)
        need(True, f"{s}: all {len(P)} coefficients vanish at the D+1 = {len(pts)} integers n = 5..{pts[-1]} => identically")
        g = grams(c, s, Fr(4))
        need(all(local(g, 4, p, eps) == 0 for p in P if len(set(p)) <= 4), f"{s}: n=4 separately, sym2 term absent for k>=1")
        g["A1_std"][0][3] += Fr(1, 10**6)
        need(any(local(g, 4, p, eps) != 0 for p in P if len(set(p)) <= 4), f"{s}: control, perturbed entry rejected at n=4")


# ---------------------------------------------------------------- brute-force free *-algebra
def pmul(a, b):
    r = {}
    for u, x in a.items():
        for v, y in b.items():
            r[u + v] = r.get(u + v, 0) + x * y
    return r


def padd(*ts):
    r = {}
    for c, a in ts:
        for u, x in a.items():
            r[u] = r.get(u, 0) + c * x
    return r


def star(a):
    return {u[::-1]: x for u, x in a.items()}


def free_expand(G, n):
    letters = range(1, n + 1)
    A = {i: {(i,): 1} for i in letters}
    A[0] = padd((1, {(): 1}), *[(-1, A[i]) for i in letters])
    total = {}

    def acc(c, mid, basis, g):
        for i, ei in enumerate(basis):
            right = pmul(mid, padd(*[(c * g[i][j], ej) for j, ej in enumerate(basis)]))
            for u, x in pmul(star(ei), right).items():
                total[u] = total.get(u, 0) + x

    for k in range(n + 1):
        O = [i for i in letters if i != k]
        N, w, b = len(O), (Fr(1) if k == 0 else Fr(1, n)), ("A0" if k == 0 else "A1")
        S = padd(*[(1, A[x]) for x in O])
        full = {"": {(): 1}, "a": S, "1a": pmul(A[k], S), "a1": pmul(S, A[k]),
                "ab": padd(*[(1, pmul(A[x], A[y])) for x in O for y in O if x != y])}
        acc(w, A[k], [full[t] for t in TYPES[b + "_triv"]], G[b + "_triv"])
        rows = []
        for x in O:
            R = padd(*[(1, A[y]) for y in O if y != x])
            e = {"x": A[x], "1x": pmul(A[k], A[x]), "x1": pmul(A[x], A[k]), "xy": pmul(A[x], R), "yx": pmul(R, A[x])}
            rows.append([e[t] for t in TYPES[b + "_std"]])
        mean = [padd(*[(Fr(1, N), r[i]) for r in rows]) for i in range(len(rows[0]))]
        for r in rows:
            acc(w / (N - 1), A[k], [padd((1, a), (-1, m)) for a, m in zip(r, mean)], G[b + "_std"])
        if N >= 4:
            c = w * G[b + "_sym2"][0][0] / (N * (N - 1) * (N - 2) * (N - 3))
            for x, y, z, v in itertools.permutations(O, 4):
                p, q = padd((1, A[x]), (-1, A[z])), padd((1, A[y]), (-1, A[v]))
                f = padd((1, pmul(p, q)), (1, pmul(q, p)))
                h = pmul(star(f), pmul(A[k], f))
                for u, t in h.items():
                    total[u] = total.get(u, 0) + c * t
        else:
            assert n == 4 and k >= 1
    return total


def part_free(n):
    c = load()
    for s, eps in SIGN.items():
        t = free_expand(grams(c, s, Fr(n)), n)
        lhs = {(): cn(Fr(n))}
        for w in itertools.permutations(range(1, n + 1), 4):
            lhs[w] = Fr(-eps)
        bad = [u for u in set(t) | set(lhs) if t.get(u, 0) != lhs.get(u, 0)]
        need(not bad, f"n={n} {s}4: exact equality on all {len(t)} words that occur (of {sum(n**i for i in range(6))} of length <= 5)")


# ---------------------------------------------------------------- LDL^T
PERM = {"U:A0_triv": (1, 0), "U:A1_triv": (2, 1, 0, 3, 4), "U:A1_std": (2, 3, 0, 1, 4),
        "L:A0_triv": (1, 0), "L:A1_triv": (4, 2, 3, 0, 1), "L:A1_std": (2, 3, 1, 0, 4)}
NULL = {"U:A1_std": ["0", "1", "-1", "1", "-1"], "L:A1_std": ["0", "1", "-1", "1", "-1"],
        "U:A1_triv": ["1", "(n-1)/n", "(n-1)/n**2", "(n-1)/n**2", "(n-1)*(n-2)/n**2"]}


def halfline_quartic(p):
    """p = a4 s^4 + a3 s (s - h)^2 + c1 s + a0 with every constant > 0 (so p > 0 on s >= 0); p lowest-first."""
    a0, a1, a2, a3, a4 = map(Fr, p)
    h = -a2 / (2 * a3)
    c1 = a1 - a3 * h * h
    assert [a0, a3 * h * h + c1, -2 * a3 * h, a3, a4] == [a0, a1, a2, a3, a4]
    return {k: str(v) for k, v in dict(a4=a4, a3=a3, h=h, c1=c1, a0=a0).items()} if min(a4, a3, c1, a0) > 0 else None


def sturm_no_root_ge0(p):
    """Exact Sturm count: number of distinct real roots of p in (0, oo) is 0, and p(0) > 0."""
    def rem(a, b):
        a = a[:]
        while len(a) >= len(b):
            q = a[-1] / b[-1]
            for i in range(len(b)):
                a[len(a) - len(b) + i] -= q * b[i]
            a.pop()
        while a and a[-1] == 0:
            a.pop()
        return a
    seq = [list(map(Fr, p)), [i * Fr(c) for i, c in enumerate(p)][1:]]
    while True:
        r = rem(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-c for c in r])
    var = lambda v: sum(a * b < 0 for a, b in zip([x for x in v if x], [x for x in v if x][1:]))
    return p[0] > 0 and var([q[0] for q in seq]) - var([q[-1] for q in seq]) == 0


def part_ldl():
    c = load()
    K, n = Qn()
    out = {"_format": "For each block: rows/cols of G reordered by perm, G[perm[i]][perm[j]] = sum_r L[i][r] D[r] L[j][r] in Q(n). "
                      "D_in_s / L_den_in_s: integer coefficients in s = n-4, lowest degree first. "
                      "Quadratic form = sum_r D[r] * B_r^* A_k B_r with B_r = sum_i L[i][r] e_{perm[i]}."}
    for key, v in c.items():
        G = [[ev(e, n, K) for e in r] for r in v["gram"]]
        m = len(G)
        pm = PERM.get(key, tuple(range(m)))
        S = [[G[i][j] for j in pm] for i in pm]
        L = [[K(int(i == j)) for j in range(m)] for i in range(m)]
        D = []
        for r in range(m):
            d = S[r][r] - sum((L[r][t] ** 2 * D[t] for t in range(r)), K(0))
            D.append(d)
            for i in range(r + 1, m):
                x = S[i][r] - sum((L[i][t] * L[r][t] * D[t] for t in range(r)), K(0))
                if d == 0:
                    assert x == 0
                else:
                    L[i][r] = x / d
        back = [[sum((L[i][r] * D[r] * L[j][r] for r in range(m)), K(0)) for j in range(m)] for i in range(m)]
        assert back == S
        ent, note = [], []
        for r, d in enumerate(D):
            num, den = ratio(d)
            rec = {"num": num, "den": den}
            assert strictly_pos(den), (key, r, "den")
            if d == 0:
                assert r == m - 1 and key in NULL
                rec["status"] = "identically zero (kernel)"
            elif strictly_pos(num):
                rec["status"] = "positive: all coefficients >= 0, constant > 0"
            elif num == [0] + num[1:] and all(x >= 0 for x in num):
                assert key.endswith("A1_sym2")
                rec["status"] = "nonnegative, vanishes exactly at n = 4"
            else:
                cert = halfline_quartic(num)
                assert key == "L:A0_triv" and cert and sturm_no_root_ge0(num), (key, r, num)
                rec["status"] = "positive for s >= 0 (explicit certificate + Sturm): num = a4 s^4 + a3 s (s-h)^2 + c1 s + a0"
                rec["halfline_certificate"] = cert
            note.append(rec["status"].split(":")[0])
            ent.append(rec)
        lden = [[ratio(L[i][j])[1] for j in range(i)] for i in range(m)]
        assert all(strictly_pos(q) for r in lden for q in r)
        if key in NULL:
            nv = [ev(e, n, K) for e in NULL[key]]
            assert all(sum((G[i][j] * nv[j] for j in range(m)), K(0)) == 0 for i in range(m))
        need(True, f"{key}: G = P L D L^T P^T in Q(n), perm {pm}; pivots: " + ", ".join(note)
             + f"; max pivot degree {max(len(e['num']) for e in ent) - 1}" + ("; claimed kernel vector verified" if key in NULL else ""))
        out[key] = {"types": v["types"], "perm": list(pm), "perm_types": [v["types"][i] for i in pm],
                    "gram": v["gram"], "L": [[str(x.as_expr()) for x in r] for r in L], "D": [str(x.as_expr()) for x in D],
                    "D_in_s": ent, "L_den_in_s": lden, "kernel": NULL.get(key), "rank": sum(d != 0 for d in D)}
        # blueprint claim 3: leading principal minors in the natural order (kernel index deleted)
        M, minor, exc = [r[:] for r in G], K(1), []
        for r in range(m - (key in NULL)):
            minor *= M[r][r]
            if not strictly_pos(ratio(minor)[0]):
                exc.append((r + 1, ratio(minor)[0]))
            for i in range(r + 1, m):
                q = M[i][r] / M[r][r]
                M[i] = [a - q * b for a, b in zip(M[i], M[r])]
        if exc:
            say(f"      natural-order leading minors without a positivity-by-coefficients certificate: {exc}")
    path = os.path.join(WS, "ldlt_exact.json")
    with open(path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=1)
    with open(path, encoding="utf-8") as f:
        back = json.load(f)
    for key, v in c.items():
        b, m = back[key], len(v["types"])
        for nn in [K(0) + n] + [Fr(q) for q in (4, 5, 6, 7, 11, 100)] + [Fr(9, 2)]:
            R = K if not isinstance(nn, Fr) else Fr
            Lm = [[ev(e, nn, R) for e in r] for r in b["L"]]
            Dm = [ev(e, nn, R) for e in b["D"]]
            for i, j in itertools.product(range(m), repeat=2):
                assert sum((Lm[i][r] * Dm[r] * Lm[j][r] for r in range(m)), R(0)) == ev(v["gram"][b["perm"][i]][b["perm"][j]], nn, R)
            if R is Fr:
                assert all(x >= 0 for x in Dm)
                for x, e in zip(Dm, b["D_in_s"]):
                    h = lambda cs: sum(q * (nn - 4) ** i for i, q in enumerate(cs))
                    assert x == h(e["num"]) / h(e["den"])
    need(True, "ldlt_exact.json re-read from disk and re-verified (symbolically and at 7 rational n)")


# ---------------------------------------------------------------- numerics
def part_num():
    import numpy as np
    c = load()
    with open(os.path.join(WS, "ldlt_exact.json"), encoding="utf-8") as f:
        F = json.load(f)
    rng = np.random.default_rng(20261)
    H = lambda M: M.conj().swapaxes(-1, -2)
    lam = lambda M: np.linalg.eigvalsh((M + H(M)) / 2)

    def psd(n, d, r):
        X = rng.normal(size=(n, d, r)) + 1j * rng.normal(size=(n, d, r))
        return X @ H(X)

    def cases(n, d):
        I = np.eye(d)
        for _ in range(3):
            B = psd(n, d, d)
            yield "A0>0 full rank", 0.8 * B / lam(B.sum(0))[-1]
        for r in sorted({1, max(1, d // 2), d}):
            B = psd(n, d, r)
            yield f"A0 singular, rank {r}", B / lam(B.sum(0))[-1]
            if n * r >= d:
                w, V = np.linalg.eigh(B.sum(0))
                R = (V / np.sqrt(w)) @ H(V)
                yield f"A0=0, rank {r}", R @ B @ R
        if d > 1:
            B = psd(n, d, 1)
            Q = np.diag([1.0] * (d - 1) + [0.0])
            B = Q @ B @ Q
            yield "singular P1", B / lam(B.sum(0))[-1]
        B = psd(n, d, d)
        B[: n // 2] = 0
        yield "half of the A_k zero", B / lam(B.sum(0))[-1]
        yield "all zero (P1=0)", np.zeros((n, d, d), complex)
        yield "A_i = I/n", np.array([I / n] * n, complex)

    werr = 0.0
    wmin = 1.0
    wrat = {"U": 0.0, "L": 0.0}
    count = 0
    for n in (4, 5, 6, 8, 12):
        fac = {}
        for s in SIGN:
            for b in TYPES:
                e = F[f"{s}:{b}"]
                fac[s, b] = ([[float(ev(x, Fr(n), Fr)) for x in r] for r in e["L"]], [float(ev(x, Fr(n), Fr)) for x in e["D"]], e["perm"])
        quads = {N: np.array(list(itertools.permutations(range(N), 4)), dtype=int).reshape(-1, 4) for N in (n, n - 1)}
        for d in (1, 2, 3, 5):
            for name, A in cases(n, d):
                count += 1
                P = A.sum(0)
                Z = [np.eye(d) - P] + list(A)
                M2 = np.einsum("iab,jbc->ijac", A, A)
                S4 = np.zeros((d, d), complex)
                for i, j, k, l in quads[n]:
                    S4 += M2[i, j] @ M2[k, l]
                cval = n * (n - 1) * (n - 2) * (n - 3) / n**4
                tot = {s: np.zeros((d, d), complex) for s in SIGN}
                for k in range(n + 1):
                    O = np.array([i for i in range(n) if i != k - 1])
                    N, w, b, X = len(O), (1.0 if k == 0 else 1.0 / n), ("A0" if k == 0 else "A1"), A[O]
                    S, Ak = X.sum(0), Z[k]
                    oth = S - X
                    tr = {"": np.eye(d), "a": S, "1a": Ak @ S, "a1": S @ Ak, "ab": (X @ oth).sum(0)}
                    st = {"x": X, "1x": Ak @ X, "x1": X @ Ak, "xy": X @ oth, "yx": oth @ X}
                    st = {t: v - v.mean(0) for t, v in st.items()}
                    if N >= 4:
                        x, y, z, v = O[quads[N]].T
                        p, q = A[x] - A[z], A[y] - A[v]
                        f = p @ q + q @ p
                        sq = (H(f) @ Ak @ f).sum(0) / (N * (N - 1) * (N - 2) * (N - 3))
                    else:
                        sq = np.zeros((d, d))
                    for s in SIGN:
                        terms = [w * fac[s, b + "_sym2"][1][0] * sq]
                        for blk, e, sc in (("_triv", tr, 1.0), ("_std", st, 1.0 / (N - 1))):
                            L, D, pm = fac[s, b + blk]
                            T = [TYPES[b + blk][i] for i in pm]
                            for r in range(len(D)):
                                B = sum(L[i][r] * e[T[i]] for i in range(len(D)))
                                t = H(B) @ Ak @ B
                                terms.append(w * sc * D[r] * (t if blk == "_triv" else t.sum(0)))
                        for t in terms:
                            wmin = min(wmin, lam(t)[0])
                            tot[s] += t
                assert np.abs(S4 - H(S4)).max() < 1e-13
                for s, eps in SIGN.items():
                    err = np.abs(tot[s] - (cval * np.eye(d) - eps * S4)).max()
                    werr = max(werr, err)
                    assert err < 1e-13, (n, d, name, s, err)
                    nrm = lam(P)[-1]
                    if nrm > 1e-12:
                        wrat[s] = max(wrat[s], lam(eps * S4)[-1] / (cval * nrm**4))
                        assert abs(lam(np.linalg.matrix_power(P, 4))[-1] - nrm**4) < 1e-12
    need(werr < 1e-13, f"{count} complex tuples x 2 signs: max identity error {werr:.2e} < 1e-13")
    need(wmin > -1e-13, f"every individual LDL^T summand PSD: worst min eigenvalue {wmin:.2e} > -1e-13")
    need(max(wrat.values()) <= 1 + 1e-12, f"norm bound: worst lambda_max(S4)/bound = {wrat['U']:.12f}, lambda_max(-S4)/bound = {wrat['L']:.6f}")


# ---------------------------------------------------------------- driver
def run(part):
    t = time.time()
    say(f"[{part}]")
    if part.startswith("free"):
        part_free(int(part[4:]))
    else:
        globals()["part_" + part]()
    say(f"  PASS [{part}] {time.time() - t:.1f}s")


def main():
    t0 = time.time()
    env = dict(os.environ, PYTHONIOENCODING="utf-8")
    start = lambda p: (p, subprocess.Popen([sys.executable, os.path.abspath(__file__), p], stdout=subprocess.PIPE,
                                           stderr=subprocess.STDOUT, text=True, encoding="utf-8", env=env))
    lines, ok = [], True
    # `num` reads the file written by `ldl`, so it goes in a second wave
    for wave in ([p for p in PARTS if p != "num"], ["num"]):
        procs = [start(p) for p in wave]
        for p, pr in procs:
            try:
                txt, _ = pr.communicate(timeout=max(1, 88 - (time.time() - t0)))
            except subprocess.TimeoutExpired:
                pr.kill()
                txt = pr.communicate()[0] + f"\nTIMEOUT [{p}]"
            good = pr.returncode == 0 and f"PASS [{p}]" in txt
            ok &= good
            say(txt.rstrip() + ("" if good else f"\n  *** FAILED [{p}]"))
            lines.append(txt.rstrip() + ("" if good else f"\n  *** FAILED [{p}]"))
        if not ok:
            break
    end = f"OVERALL: {'PASS' if ok else 'FAIL'}  ({time.time() - t0:.1f}s wall)"
    say(end)
    with open(os.path.join(WS, "logs", "referee_r1_verify.log"), "w", encoding="utf-8") as f:
        f.write("\n".join(lines + [end]) + "\n")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    if len(sys.argv) > 1:
        run(sys.argv[1])
    else:
        main()
