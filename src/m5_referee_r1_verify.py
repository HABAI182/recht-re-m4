"""Independent zero-trust referee verifier for the m = 5 threshold claim (round 1).

Imports no project code.  Inputs: the Gram matrices of workspace/m5_certificate_exact.json, the
five vectors printed in workspace/m5_blueprint.md (typed in below), and, for a cross-check only,
the submitted factors (preserved in workspace/logs/m5_ldlt_exact_step5_original.json);
workspace/m5_ldlt_exact.json is rewritten from the factors computed here.

Conventions re-derived from the "conventions" field of the certificate:
  A_0 = 1 - sum A_i, w_0 = 1, w_k = 1/n, O_k = {1..n}\\{k}, N = |O_k|
  RHS = sum_k w_k [ sum_ij T_ij e_i^* A_k e_j + 1/(N-1) sum_{x in O_k} sum_ij S_ij h_i(x)^* A_k h_j(x)
                    + q/(N)_4 sum_{x,y,z,w distinct in O_k} f^* A_k f ]
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import ast
import functools
import itertools
import json
import subprocess
import sys
import threading
import time
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt

import numpy as np
import sympy as sp
from sympy import QQ, field

T0 = time.time()
HARD_LIMIT = 85.0
# Independent parts; each check belongs to exactly one part (chosen by its name prefix).
PARTS = {"exact": ("0.", "1.", "2a.free", "2a.sym2"), "controls": ("2a.control",), "symbolic": ("2b.",),
         "interpU": ("2c.interpolation_U", "2c.control"), "interpL": ("2c.interpolation_L",),
         "ldlt": ("3.", "4.")}
PART = sys.argv[1] if len(sys.argv) > 1 else "all"
WS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "workspace")
RESULTS = {}


def driver():
    """Run all parts as concurrent child processes and merge their output into one log."""
    procs = {q: subprocess.Popen([sys.executable, os.path.abspath(__file__), q], stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT, text=True, encoding="utf-8",
                                 env={**os.environ, "PYTHONIOENCODING": "utf-8"}) for q in PARTS}
    failed, total = [], 0
    with open(os.path.join(WS, "logs", "m5_referee_r1_verify.log"), "w", encoding="utf-8") as log:
        def both(line):
            print(line, flush=True)
            log.write(line + "\n")
        for q, pr in procs.items():
            text = pr.communicate()[0]
            both(f"===== part {q} (exit {pr.returncode}) =====")
            both(text.rstrip())
            total += text.count("] PASS ") + text.count("] FAIL ")
            if pr.returncode != 0 or "RESULT PASS" not in text:
                failed.append(q)
        both(f"===== TOTAL {total} checks in {time.time() - T0:.1f}s, failed parts: {failed} =====")
        both("OVERALL " + ("PASS" if not failed else "FAIL"))
    sys.exit(1 if failed else 0)


if PART == "all":
    driver()
assert PART in PARTS


def say(*a):
    msg = " ".join(str(x) for x in a)
    line = f"[{time.time() - T0:6.2f}s] {msg}"
    print(line, flush=True)


def check(name, ok, info=""):
    ok = bool(ok)
    if not name.startswith(PARTS[PART]):   # reported by another part; must still hold here
        assert ok, name
        return ok
    assert name not in RESULTS, name
    RESULTS[name] = ok
    say(("PASS " if ok else "FAIL ") + name, info)
    return ok


def _timeout():
    say("HARD TIMEOUT")
    os._exit(3)


_timer = threading.Timer(HARD_LIMIT, _timeout)
_timer.daemon = True
_timer.start()

# ---------------------------------------------------------------- exact parsing
K, s = field("s", QQ)
n_s = s + 6


def parse(expr, val):
    """Evaluate a rational expression in n with exact arithmetic (no Python floats possible)."""
    one = val / val

    def go(e):
        if isinstance(e, ast.Expression):
            return go(e.body)
        if isinstance(e, ast.Constant):
            assert type(e.value) is int
            return one * e.value
        if isinstance(e, ast.Name):
            assert e.id == "n"
            return val
        if isinstance(e, ast.UnaryOp) and isinstance(e.op, ast.USub):
            return -go(e.operand)
        if isinstance(e, ast.BinOp):
            if isinstance(e.op, ast.Pow):
                assert type(e.right.value) is int and e.right.value >= 0
                return go(e.left) ** e.right.value
            a, b = go(e.left), go(e.right)
            if isinstance(e.op, ast.Add):
                return a + b
            if isinstance(e.op, ast.Sub):
                return a - b
            if isinstance(e.op, ast.Mult):
                return a * b
            if isinstance(e.op, ast.Div):
                return a / b
        raise ValueError(ast.dump(e))
    return go(ast.parse(expr, mode="eval"))


CERT = json.load(open(os.path.join(WS, "m5_certificate_exact.json"), encoding="utf-8"))["gram"]
TRIV0, TRIV1 = ["", "ab"], ["", "a", "1a", "a1", "ab"]
STD0, STD1 = ["xy", "yx"], ["x", "1x", "x1", "xy", "yx"]
EXPECT = {"A0_triv": TRIV0, "A0_std": STD0, "A0_sym2": ["sym2"],
          "A1_triv": TRIV1, "A1_std": STD1, "A1_sym2": ["sym2"]}
EPS = {"U": 1, "L": -1}


def grams(sign, val):
    return {b: [[parse(e, val) for e in row] for row in CERT[sign][b]["gram"]] for b in EXPECT}


ok = True
for sg in "UL":
    ok &= set(CERT[sg]) == set(EXPECT)
    for b in EXPECT:
        ok &= CERT[sg][b]["types"] == EXPECT[b]
GS = {sg: grams(sg, n_s) for sg in "UL"}
for sg in "UL":
    for b, G in GS[sg].items():
        m = len(EXPECT[b])
        ok &= len(G) == m and all(len(r) == m for r in G)
        ok &= all(G[i][j] == G[j][i] for i in range(m) for j in range(m))
check("0.input_shape_and_symmetry", ok, "12 blocks, symmetric over Q(n)")


# ================================================================ 1. n = 5 counterexample
def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def gconj(a):
    return (a[0], -a[1])


def mmul(X, Y):
    return [[gadd(gmul(X[i][0], Y[0][j]), gmul(X[i][1], Y[1][j])) for j in range(2)] for i in range(2)]


def madd(X, Y):
    return [[gadd(X[i][j], Y[i][j]) for j in range(2)] for i in range(2)]


V5 = [((-3, -2), (-2, 1)), ((2, -3), (2, -1)), ((1, -1), (3, 3)), ((-2, -3), (2, 1)), ((-1, -2), (-2, 3))]
A5 = [[[gmul(v[i], gconj(v[j])) for j in range(2)] for i in range(2)] for v in V5]
Z2 = [[(0, 0), (0, 0)], [(0, 0), (0, 0)]]
ok = True
for A in A5:
    det = gadd(gmul(A[0][0], A[1][1]), tuple(-t for t in gmul(A[0][1], A[1][0])))
    ok &= all(A[i][j] == gconj(A[j][i]) for i in range(2) for j in range(2))
    ok &= det == (0, 0) and A[0][0][0] > 0 and A[1][1][0] > 0
check("1.A_i_hermitian_psd_rank_one", ok, "A_i = v v^*, det = 0, diagonal > 0")
P5 = Z2
for A in A5:
    P5 = madd(P5, A)
check("1.sum_is_46_I", P5 == [[(46, 0), (0, 0)], [(0, 0), (46, 0)]], P5)
S5, cnt = Z2, 0
for perm in itertools.permutations(range(5)):
    M = A5[perm[0]]
    for t in perm[1:]:
        M = mmul(M, A5[t])
    S5 = madd(S5, M)
    cnt += 1
check("1.S5_literal_120_permutations", cnt == 120, S5)
check("1.S5_hermitian", all(S5[i][j] == gconj(S5[j][i]) for i in range(2) for j in range(2)))
check("1.S5_matches_blueprint",
      S5 == [[(-7615392, 0), (-311296, -289376)], [(-311296, 289376), (-7700128, 0)]])
aa, dd = S5[0][0][0], S5[1][1][0]
tr = aa + dd
disc = (aa - dd) ** 2 + 4 * (S5[0][1][0] ** 2 + S5[0][1][1] ** 2)
lam = sp.Matrix(2, 2, lambda i, j: S5[i][j][0] + sp.I * S5[i][j][1]).eigenvals()
rt = sp.sqrt(disc)
check("1.exact_eigenvalues", len(lam) == 2 and all(
    any(sp.expand(k - (sp.Integer(tr) + e * rt) / 2) == 0 for k in lam) for e in (1, -1)),
    f"(trace {tr} +- sqrt({disc}))/2 = {sp.simplify((tr + rt) / 2)}, {sp.simplify((tr - rt) / 2)}")
# both eigenvalues negative <=> tr < 0 and det > 0; then ||S5|| = (-tr + sqrt(disc))/2
check("1.norm_is_minus_lambda_min", tr < 0 and tr * tr > disc, f"||S5|| = ({-tr}+sqrt({disc}))/2")
R = F(120 * 46 ** 5, 5 ** 5)
gap = 2 * R + tr           # ||S5|| > R  <=>  sqrt(disc) > 2R + tr
check("1.strict_violation_exact", gap > 0 and disc > gap * gap, f"disc={disc} > (2R+tr)^2={gap * gap}")
q = 10 ** 12
lo, hi = (F(isqrt(disc * q * q) + e, q) for e in (0, 1))
rlo, rhi = (-tr + lo) / 2 / R, (-tr + hi) / 2 / R
check("1.violation_ratio_rational_bracket", 1 < rlo < rhi and rhi - rlo < F(1, 10 ** 12),
      f"ratio in [{sp.N(sp.Rational(rlo.numerator, rlo.denominator), 15)}, +1e-12]")


def qform(u):
    t = (0, 0)
    for i in range(2):
        for j in range(2):
            t = gadd(t, gmul(gmul(gconj(u[i]), S5[i][j]), u[j]))
    assert t[1] == 0
    return t[0]


best = None
for a, b, c in itertools.product(range(-4, 5), range(-4, 5), range(1, 5)):
    u = ((a, b), (c, 0))
    nn = a * a + b * b + c * c
    if qform(u) + R * nn < 0 and (best is None or nn < best[1]):
        best = (u, nn, qform(u))
check("1.integer_test_vector", best is not None,
      f"u={best[0]}, |u|^2={best[1]}, u*S5u={best[2]}, -u*S5u/(|u|^2 R)={float(-best[2] / (best[1] * R)):.6f} > 1")


# ================================================================ 2a. literal free *-algebra
def f_add(acc, d, c):
    for w, v in d.items():
        acc[w] += c * v


def f_mul(a, b, acc=None, c=1):
    acc = defaultdict(F) if acc is None else acc
    for w1, v1 in a.items():
        t = c * v1
        for w2, v2 in b.items():
            acc[w1 + w2] += t * v2
    return acc


def f_adj(a):
    return {w[::-1]: v for w, v in a.items()}


def triv_poly(t, k, O):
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
    raise ValueError(t)


def std_poly(t, k, O, x):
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


def rhs_literal(G, n, adj=f_adj):
    total = defaultdict(F)
    letters = range(1, n + 1)
    for k in range(0, n + 1):
        O = [i for i in letters if i != k]
        N = len(O)
        Ak = {(): 1, **{(i,): -1 for i in letters}} if k == 0 else {(k,): 1}
        w = F(1) if k == 0 else F(1, n)
        p = "A0" if k == 0 else "A1"
        # trivial block
        es = [triv_poly(t, k, O) for t in EXPECT[p + "_triv"]]
        for i, ei in enumerate(es):
            right = defaultdict(F)
            for j, ej in enumerate(es):
                f_add(right, ej, G[p + "_triv"][i][j])
            f_mul(f_mul(adj(ei), Ak), right, total, w)
        # standard block, centred
        types = EXPECT[p + "_std"]
        raw = {x: [std_poly(t, k, O, x) for t in types] for x in O}
        mean = []
        for i in range(len(types)):
            m = defaultdict(F)
            for x in O:
                f_add(m, raw[x][i], F(1, N))
            mean.append(m)
        for x in O:
            hs = []
            for i in range(len(types)):
                h = defaultdict(F)
                f_add(h, raw[x][i], 1)
                f_add(h, mean[i], -1)
                hs.append(h)
            for i, hi_ in enumerate(hs):
                right = defaultdict(F)
                for j, hj in enumerate(hs):
                    f_add(right, hj, G[p + "_std"][i][j])
                f_mul(f_mul(adj(hi_), Ak), right, total, w / (N - 1))
        # pair block, literal quadruples (integer accumulation, scalar applied once)
        acc = defaultdict(int)
        for x, y, z, u in itertools.permutations(O, 4):
            f = defaultdict(int)
            for (a, sa), (b, sb) in itertools.product(((x, 1), (z, -1)), ((y, 1), (u, -1))):
                f[(a, b)] += sa * sb
                f[(b, a)] += sa * sb
            f_mul(f_mul(adj(f), Ak, defaultdict(int)), f, acc)
        f_add(total, acc, w * G[p + "_sym2"][0][0] / (N * (N - 1) * (N - 2) * (N - 3)))
    return {w: v for w, v in total.items() if v != 0}


def lhs_literal(n, eps):
    c = F(1)
    for i in range(5):
        c *= F(n - i, n)
    out = {p: F(-eps) for p in itertools.permutations(range(1, n + 1), 5)}
    out[()] = c
    return out, c


if PART == "exact":
    for nn in (6, 7, 8):
        for sg in "UL":
            lhs, c = lhs_literal(nn, EPS[sg])
            assert c == F((nn - 1) * (nn - 2) * (nn - 3) * (nn - 4), nn ** 4)
            rhs = rhs_literal(grams(sg, F(nn)), nn)
            check(f"2a.free_algebra_{sg}_n{nn}", rhs == lhs,
                  f"{len(lhs)} nonzero words out of {sum(nn ** i for i in range(6))}, c={c}")
    # n = 5 is also inside the domain of the identity: used below for the failure of positivity
    for sg in "UL":
        check(f"2a.free_algebra_{sg}_n5_identity_only", rhs_literal(grams(sg, F(5)), 5) == lhs_literal(5, EPS[sg])[0],
              "identity persists at n=5; only positivity can fail")


# negative controls
if PART == "controls":
    lhsU, lhsL = lhs_literal(6, 1)[0], lhs_literal(6, -1)[0]
    missed, tested = [], 0
    for sg, lh in (("U", lhsU), ("L", lhsL)):
        base = grams(sg, F(6))
        for b in EXPECT:
            for i in range(len(base[b])):
                for j in range(i, len(base[b])):
                    if b.startswith("A1_std") and (i, j) != (1, 3) or b == "A1_triv" and j < 3:
                        continue
                    G = grams(sg, F(6))
                    G[b][i][j] += F(1, 10 ** 6)
                    G[b][j][i] = G[b][i][j]
                    tested += 1
                    if rhs_literal(G, 6) == lh:
                        missed.append((sg, b, i, j))
    check("2a.control_perturbed_entries", not missed, f"all {tested} tested 1e-6 changes of one entry are detected")
    check("2a.control_flipped_sign", rhs_literal(grams("U", F(6)), 6) != lhsL and rhs_literal(grams("L", F(6)), 6) != lhsU)
    check("2a.control_missing_adjoint", all(rhs_literal(grams(sg, F(6)), 6, adj=lambda a: a) != lh
                                           for sg, lh in (("U", lhsU), ("L", lhsL))))


# relation with the r-parametrisation of AutoMath/RechtRe4/Blocks.lean:
#   sum_{4 distinct} f^* M f = 4 (N-1)(N-2) sum_{x != y} Xh^* M Xh,  Xh = projected pair
if PART == "exact":
    ok = True
    for N in (5, 6, 7):
        O = range(N)
        left = defaultdict(F)
        for x, y, z, u in itertools.permutations(O, 4):
            f = defaultdict(int)
            for (a, sa), (b, sb) in itertools.product(((x, 1), (z, -1)), ((y, 1), (u, -1))):
                f[(a, b)] += sa * sb
                f[(b, a)] += sa * sb
            f_mul(f_mul(f_adj(f), {("M",): 1}), f, left)
        row = {x: {**{(x, y): F(1) for y in O if y != x}, **{(y, x): F(1) for y in O if y != x}} for x in O}
        right = defaultdict(F)
        for x, y in itertools.permutations(O, 2):
            X = defaultdict(F, {(x, y): F(1), (y, x): F(1)})
            f_add(X, row[x], F(-1, N - 2))
            f_add(X, row[y], F(-1, N - 2))
            for a, b in itertools.permutations(O, 2):
                X[(a, b)] += F(2, (N - 1) * (N - 2))
            f_mul(f_mul(f_adj(X), {("M",): 1}), X, right, F(4 * (N - 1) * (N - 2)))
        ok &= {w: v for w, v in left.items() if v} == {w: v for w, v in right.items() if v}
    check("2a.sym2_equals_Lean_pair_projection", ok, "N=5,6,7; hence Lean r = 4 q / (N (N-3))")


# ================================================================ 2b. symbolic in n, 76 patterns
def patterns(L):
    def go(pre, m):
        if len(pre) == L:
            yield tuple(pre)
            return
        for a in range(m + 1):
            yield from go(pre + [a], max(m, a + 1))
    yield from go([], 0)


PATS = [p for L in range(6) for p in patterns(L)]
check("2b.number_of_patterns", len(PATS) == 76, "1+1+2+5+15+52")


def count(variables, neq, word, pat, n):
    """Number of maps variables -> {1..n} respecting neq and sending word to the fixed pattern word."""
    asg = {}
    for v, a in zip(word, pat):
        if asg.setdefault(v, a) != a:
            return 0
    nb = defaultdict(set)
    for a, b in neq:
        nb[a].add(b)
        nb[b].add(a)
    if any(a in asg and b in asg and asg[a] == asg[b] for a, b in neq):
        return 0
    free = [v for v in variables if v not in asg]

    def go(i, used):
        if i == len(free):
            return n ** 0
        v, tot = free[i], 0
        bad = {asg[u] for u in nb[v] if u in asg}
        for a in range(used):
            if a not in bad:
                asg[v] = a
                tot = tot + go(i + 1, used)
        asg[v] = used
        tot = tot + (n - used) * go(i + 1, used + 1)
        del asg[v]
        return tot
    return go(0, len(set(pat)))


def sym_triv(t, tag, k):
    a, b = "a" + tag, "b" + tag
    w = {"": [], "a": [a], "1a": ["k", a], "a1": [a, "k"], "ab": [a, b]}[t]
    vs = [v for v in w if v != "k"]
    ne = list(itertools.combinations(vs, 2)) + ([(v, "k") for v in vs] if k else [])
    return w, vs, ne


def sym_std(t, x, tag, k):
    y = "y" + tag
    w = {"x": [x], "1x": ["k", x], "x1": [x, "k"], "xy": [x, y], "yx": [y, x]}[t]
    vs = [y] if y in w else []
    ne = [(x, y)] if vs else []
    if k:
        ne += [(v, "k") for v in vs]
    return w, vs, ne


def rhs_patterns(G, n, adj=True):
    """Coefficient of each pattern word, with n an element of Q(s)."""
    res = defaultdict(lambda: n * 0)
    byL = defaultdict(list)
    for p in PATS:
        byL[len(p)].append(p)

    def emit(coef, wl, wr, vs, ne, k):
        l = wl[::-1] if adj else wl
        mids = [(["k"], 1, ["k"])] if k else [([], 1, []), (["j"], -1, ["j"])]
        for mid, sgn, extra in mids:
            w = l + mid + wr
            for p in byL[len(w)]:
                c = count(vs + extra, ne, w, p, n)
                if c != 0:
                    res[p] = res[p] + coef * sgn * c

    for k in (0, 1):
        pre = f"A{k}"
        N = n - k
        w = n ** 0 / n if k else n ** 0
        for (i, ti), (j, tj) in itertools.product(enumerate(EXPECT[pre + "_triv"]), repeat=2):
            wl, vl, nl = sym_triv(ti, "L", k)
            wr, vr, nr = sym_triv(tj, "R", k)
            emit(w * G[pre + "_triv"][i][j], wl, wr, vl + vr, nl + nr, k)
        for (i, ti), (j, tj) in itertools.product(enumerate(EXPECT[pre + "_std"]), repeat=2):
            for xl, xr in itertools.product(("x", "xL"), ("x", "xR")):
                cf = w * G[pre + "_std"][i][j] / (N - 1)
                xs = ["x"]
                for xx in (xl, xr):
                    if xx != "x":
                        cf = -cf / N
                        xs.append(xx)
                wl, vl, nl = sym_std(ti, xl, "L", k)
                wr, vr, nr = sym_std(tj, xr, "R", k)
                emit(cf, wl, wr, xs + vl + vr, nl + nr + ([(v, "k") for v in xs] if k else []), k)
        cf = w * G[pre + "_sym2"][0][0] / (N * (N - 1) * (N - 2) * (N - 3))
        vs = list("xyzw")
        ne = list(itertools.combinations(vs, 2)) + ([(v, "k") for v in vs] if k else [])
        fw = []
        for (a, sa), (b, sb) in itertools.product((("x", 1), ("z", -1)), (("y", 1), ("w", -1))):
            fw += [([a, b], sa * sb), ([b, a], sa * sb)]
        for (u, su), (v, sv) in itertools.product(fw, repeat=2):
            emit(cf * su * sv, u, v, vs, ne, k)
    return res


def target(p, n, eps):
    if p == ():
        return n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / n ** 5
    return -eps * n ** 0 if p == (0, 1, 2, 3, 4) else n * 0


if PART == "symbolic":
    SYM = {}
    for sg in "UL":
        SYM[sg] = rhs_patterns(GS[sg], n_s)
        bad = [p for p in PATS if SYM[sg][p] - target(p, n_s, EPS[sg]) != 0]
        check(f"2b.symbolic_identity_{sg}", not bad, f"76/76 patterns exact over Q(n), bad={bad}")
    Gp = {b: [list(r) for r in M] for b, M in GS["U"].items()}
    Gp["A1_std"][3][4] += K(1) / 10 ** 6
    Gp["A1_std"][4][3] += K(1) / 10 ** 6
    Rp, Ra = rhs_patterns(Gp, n_s), rhs_patterns(GS["U"], n_s, adj=False)
    c1 = [p for p in PATS if Rp[p] - target(p, n_s, 1) != 0]
    c2 = [p for p in PATS if SYM["U"][p] - target(p, n_s, -1) != 0]
    c3 = [p for p in PATS if Ra[p] - target(p, n_s, 1) != 0]
    check("2b.controls_symbolic", c1 and c2 == [(0, 1, 2, 3, 4)] and c3,
          f"perturbed: {len(c1)} bad patterns; flipped sign: {len(c2)}; missing adjoint: {len(c3)}")


# ================================================================ 2c. dual algorithm + interpolation
# Coefficient extraction at integer n: split the word at the middle letter and read off the
# coefficients of both halves as functions; free indices appear only as multiplicities.
def ct(t, u, k):
    if any(a == b for a, b in itertools.combinations(u, 2)):
        return 0
    if t in ("", "ab"):
        return int(len(u) == len(t) and k not in u)
    if t == "a":
        return int(len(u) == 1 and u[0] != k)
    if t == "1a":
        return int(len(u) == 2 and u[0] == k)
    return int(len(u) == 2 and u[1] == k)


def cs(t, u, x, k):
    if t == "x":
        return int(u == (x,))
    if len(u) != 2 or u[0] == u[1]:
        return 0
    if t == "1x":
        return int(u == (k, x))
    if t == "x1":
        return int(u == (x, k))
    return int(k not in u and u[0 if t == "xy" else 1] == x)


def ff(a, r):
    out = 1
    for i in range(r):
        out *= a - i
    return out


_sq = {}


def sym2_table(u, v, avail):
    """sum over 4 distinct slots of f_u f_v, sorted by the number of slots outside avail."""
    key = (u, v, avail)
    if key not in _sq:
        tab = [0] * 5
        if len(u) == 2 and len(v) == 2:
            for sl in itertools.product(list(avail) + [None], repeat=4):
                ins = [a for a in sl if a is not None]
                if len(set(ins)) < len(ins):
                    continue
                x, y, z, w = sl

                def c(a):
                    return int(a == x) - int(a == z)

                def d(a):
                    return int(a == y) - int(a == w)
                fu = c(u[0]) * d(u[1]) + d(u[0]) * c(u[1])
                fv = c(v[0]) * d(v[1]) + d(v[0]) * c(v[1])
                tab[4 - len(ins)] += fu * fv
        _sq[key] = tab
    return _sq[key]


@functools.lru_cache(maxsize=None)
def std_rows(pre, u, avail, k):
    """(index, raw coefficients of u for x in avail, their sum) for the words that can produce u."""
    rows = []
    for i, ti in enumerate(EXPECT[pre + "_std"]):
        c = [cs(ti, u, x, k) for x in avail]
        if any(c):
            rows.append((i, c, sum(c)))
    return rows


def half_product(G, pre, u, v, k, n, used):
    """Coefficient of (rev u) . v in the block with middle factor removed; used = letters of the word."""
    N = n if k is None else n - 1
    tot = F(0)
    tt = EXPECT[pre + "_triv"]
    for i, ti in enumerate(tt):
        if ct(ti, u, k):
            for j, tj in enumerate(tt):
                if ct(tj, v, k):
                    tot += G[pre + "_triv"][i][j]
    avail = tuple(a for a in used if a != k)
    outside = N - len(avail)
    lefts, rights = std_rows(pre, u, avail, k), std_rows(pre, v, avail, k)
    for i, cu, mu in lefts:                 # N * (centred coefficient) is an integer
        for j, cv, mv in rights:
            val = sum((N * a - mu) * (N * b - mv) for a, b in zip(cu, cv)) + outside * mu * mv
            if val:
                tot += G[pre + "_std"][i][j] * F(val, N * N * (N - 1))
    tab = sym2_table(u, v, avail)
    if any(tab):
        val = sum(t * ff(outside, r) for r, t in enumerate(tab))
        tot += G[pre + "_sym2"][0][0] * val / ff(N, 4)
    return tot


def dual_coefficient(G, p, n):
    used = tuple(sorted(set(p)))
    tot = F(0)
    for i in range(len(p) + 1):
        tot += half_product(G, "A0", p[:i][::-1], p[i:], None, n, used)
    for i in range(len(p)):
        tot -= half_product(G, "A0", p[:i][::-1], p[i + 1:], None, n, used)
        tot += half_product(G, "A1", p[:i][::-1], p[i + 1:], p[i], n, used) / n
    return tot


def degs(f):
    return f.numer.degree(), f.denom.degree()


for sg in {"interpU": "U", "interpL": "L"}.get(PART, ""):
    # Every denominator divides Delta = lcm(Gram) * n * n^2 (n-1)^2 * (n-1)(n-2) * n(n-1)(n-2)(n-3)(n-4)
    lc = K(1).numer
    growth = 0
    for b in EXPECT:
        for e in itertools.chain(*GS[sg][b]):
            lc = lc.lcm(e.denom)
            if e != 0:
                a, d = degs(e)
                growth = max(growth, a - d)
    ns = n_s
    Delta = K(lc) * ns ** 4 * (ns - 1) ** 4 * (ns - 2) ** 2 * (ns - 3) * (ns - 4)
    assert Delta.denom.degree() <= 0
    assert (Delta / ns ** 4).denom.degree() <= 0
    bound = Delta.numer.degree() + growth + 4      # multiplicities have degree <= 4 in n
    pts = range(6, 6 + bound + 1 + 3)
    bad = 0
    for m in pts:
        G = grams(sg, F(m))
        for p in PATS:
            val = dual_coefficient(G, p, m)
            if val != target(p, F(m), EPS[sg]):
                bad += 1
    check(f"2c.interpolation_{sg}", bad == 0,
          f"residual*Delta has degree <= {bound}; vanishes at {len(pts)} integers n=6..{pts[-1]} for 76 patterns")
if PART == "interpU":
    G = grams("L", F(9))
    G["A0_std"][0][1] += F(1, 10 ** 6)
    check("2c.control_dual_detects_change", any(dual_coefficient(G, p, 9) != target(p, F(9), -1) for p in PATS))


# ================================================================ 3. exact LDL^T over Q(n)
def positive_parts(f):
    """Reduced fraction with positive leading denominator; coefficient lists in s, high to low."""
    nu, de = f.numer, f.denom
    if de.LC < 0:
        nu, de = -nu, -de

    def co(p):
        d = max(p.degree(), 0) if p != 0 else 0
        out = [QQ(0)] * (d + 1)
        for (e,), c in p.terms():
            out[d - e] = c
        return out
    return co(nu), co(de)


def strictly_pos(cs_):
    return all(c >= 0 for c in cs_) and cs_[-1] > 0


def ldl(M):
    m = len(M)
    L = [[K(int(i == j)) for j in range(m)] for i in range(m)]
    D = []
    W = [list(r) for r in M]
    for r in range(m):
        d = W[r][r]
        D.append(d)
        if d == 0:
            assert all(W[i][r] == 0 for i in range(r, m)), "zero pivot with nonzero column"
            continue
        for i in range(r + 1, m):
            L[i][r] = W[i][r] / d
        for i in range(r + 1, m):
            for j in range(r + 1, m):
                W[i][j] = W[i][j] - L[i][r] * W[r][j]
    return L, D


def recompose(L, D):
    m = len(D)
    return [[sum((L[i][r] * D[r] * L[j][r] for r in range(m)), K(0)) for j in range(m)] for i in range(m)]


LDL_PATH = os.path.join(WS, "m5_ldlt_exact.json")
nsym = sp.Symbol("n")


def to_str(f):
    """Factored string in n."""
    nu, de = positive_parts(f)
    e = sp.Poly([sp.Rational(int(c.numerator), int(c.denominator)) for c in nu], nsym).compose(sp.Poly(nsym - 6, nsym)).as_expr()
    g = sp.Poly([sp.Rational(int(c.numerator), int(c.denominator)) for c in de], nsym).compose(sp.Poly(nsym - 6, nsym)).as_expr()
    return str(sp.factor(e / g))


def ints(cs_):
    """Clear rational content so that the exported lists are integers."""
    m = 1
    for c in cs_:
        m = m * int(c.denominator) // sp.igcd(m, int(c.denominator))
    return m, [int(c * m) for c in cs_]


if PART == "ldlt":
    # the file as submitted, preserved before it was rewritten by this script
    old = json.load(open(os.path.join(WS, "logs", "m5_ldlt_exact_step5_original.json"), encoding="utf-8"))
    out = {"_format": "Per sign (U: eps=+1, L: eps=-1) and block: G[perm[i]][perm[j]] = sum_r L_full[i][r] D_full[r] "
                      "L_full[j][r] over Q(n). D, L are the leading part on pd_index (all pivots > 0). "
                      "Coefficient lists are in s = n-6, highest degree first; pivot = num/den.",
           "_generated_by": "src/m5_referee_r1_verify.py"}
    allpos = alldens = agree = zero_ok = minors_ok = True
    npiv = nzero = 0
    FAC = {}
    degree_table = []
    for sg in "UL":
        out[sg] = {}
        for b in EXPECT:
            G, meta = GS[sg][b], CERT[sg][b]
            m = len(G)
            pdx = meta["pd_index"]
            perm = pdx + [i for i in range(m) if i not in pdx]
            L, D = ldl([[G[i][j] for j in perm] for i in perm])
            assert recompose(L, D) == [[G[i][j] for j in perm] for i in perm]
            r = len(pdx)
            zero_ok &= all(d == 0 for d in D[r:]) and all(d != 0 for d in D[:r])
            nzero += m - r
            if meta["kernel"] is not None:
                v = [parse(e, n_s) for e in meta["kernel"]]
                zero_ok &= all(sum((G[i][j] * v[j] for j in range(m)), K(0)) == 0 for i in range(m))
                zero_ok &= m - r == 1 and v[perm[-1]] != 0
            else:
                zero_ok &= m == r
            pn, pd_ = [], []
            for d in D[:r]:
                a, c = positive_parts(d)
                allpos &= strictly_pos(a)
                alldens &= strictly_pos(c)
                npiv += 1
                ma, ia = ints(a)
                mc, ic = ints(c)
                # d = (ia/ma)/(ic/mc)
                g = sp.igcd(*([mc * t for t in ia] + [ma * t for t in ic]))
                pn.append([mc * t // g for t in ia])
                pd_.append([ma * t // g for t in ic])
            for row in L:
                for e in row:
                    alldens &= strictly_pos(positive_parts(e)[1])
            for row in G:
                for e in row:
                    alldens &= strictly_pos(positive_parts(e)[1])
            o = old[sg][b]
            agree &= o["pd_index"] == pdx
            agree &= [parse(e, n_s) for e in o["D"]] == D[:r]
            agree &= [[parse(e, n_s) for e in row] for row in o["L"]] == [row[:r] for row in L[:r]]
            minor = K(1)
            for d, mn in zip(D, o["minor_numerators_in_s=n-6"]):   # submitted minors: ratio is a positive function
                minor = minor * d
                a, c = positive_parts(minor / parse(mn.replace("s", "n"), s))
                minors_ok &= strictly_pos(a) and strictly_pos(c)
            FAC[sg, b] = (perm, L, D)
            degree_table.append((sg, b, [(len(x) - 1, len(y) - 1) for x, y in zip(pn, pd_)], m - r))
            Lf = [[to_str(e) for e in row] for row in L]
            Df = [to_str(e) for e in D]
            out[sg][b] = {"types": EXPECT[b], "pd_index": pdx, "perm": perm, "kernel": meta["kernel"],
                          "D": Df[:r], "L": [row[:r] for row in Lf[:r]], "D_full": Df, "L_full": Lf,
                          "pivot_num_coeffs_s": pn, "pivot_den_coeffs_s": pd_,
                          "pivot_degrees_num_den": [[len(x) - 1, len(y) - 1] for x, y in zip(pn, pd_)],
                          "positivity": ["all coefficients >= 0, constant term > 0"] * r + ["identically 0"] * (m - r)}
    check("3.PLDLtPt_equals_G", True, "12 blocks, full size, exact over Q(n) (asserted per block)")
    check("3.zero_pivots_and_kernels", zero_ok and nzero == 3,
          f"{nzero} identically-zero last pivots: U:A1_triv, U:A1_std, L:A1_std; the 3 stated kernels hold")
    check("3.all_pivots_positive", allpos, f"{npiv} nonzero pivots, numerators have coefficients >= 0 in s and constant > 0")
    check("3.all_denominators_positive", alldens, "all G, D, L denominators: coefficients >= 0 in s, constant > 0")
    check("3.agrees_with_submitted_factors", agree, "submitted D, L equal the recomputed ones entry by entry")
    check("3.submitted_minor_numerators", minors_ok, "each equals the recomputed leading minor up to a positive factor")
    for t in degree_table:
        say("     pivot degrees (num,den)", *t[:3], f"zero pivots: {t[3]}")

    tmp = LDL_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(out, fh, indent=1)
    back = json.load(open(tmp, encoding="utf-8"))
    ok = True
    for sg in "UL":
        for b in EXPECT:
            o = back[sg][b]
            m = len(o["perm"])
            L = [[parse(e, n_s) for e in row] for row in o["L_full"]]
            D = [parse(e, n_s) for e in o["D_full"]]
            G = GS[sg][b]
            ok &= recompose(L, D) == [[G[i][j] for j in o["perm"]] for i in o["perm"]]
            ok &= all(L[i][j] == int(i == j) for i in range(m) for j in range(i, m))
            for d, a, c in zip(D, o["pivot_num_coeffs_s"], o["pivot_den_coeffs_s"]):
                hv = [K(0), K(0)]
                for t, lst in enumerate((a, c)):
                    for z in lst:
                        hv[t] = hv[t] * s + z
                ok &= d * hv[1] - hv[0] == 0 and min(a) >= 0 and min(c) >= 0 and a[-1] > 0 and c[-1] > 0
    if check("3.exported_file_roundtrip", ok, "factors re-read from disk recompose to G; coefficient lists match"):
        os.replace(tmp, LDL_PATH)

    # controls: positivity must break at n = 5 for L (counterexample), test is sensitive to sign
    neg5 = {}
    for sg in "UL":
        for b in EXPECT:
            perm, L, D = FAC[sg, b]
            G5 = grams(sg, F(5))[b]
            ev = np.linalg.eigvalsh(np.array([[float(x) for x in r] for r in G5]))
            neg5[sg, b] = ev[0]
    G5 = grams("L", F(5))["A0_triv"], grams("L", F(5))
    viol = [b for b in EXPECT if neg5["L", b] < -1e-9]
    minors = []
    for b in viol:                     # exact confirmation by a negative 2x2 or 1x1 principal minor
        M = grams("L", F(5))[b]
        r = range(len(M))
        minors += [(b, (i,), M[i][i]) for i in r if M[i][i] < 0]
        minors += [(b, (i, j), M[i][i] * M[j][j] - M[i][j] ** 2) for i in r for j in r if i < j and M[i][i] * M[j][j] < M[i][j] ** 2]
    check("3.control_L_fails_at_n5", minors, f"exact negative principal minors of L at n=5, e.g. {minors[:2]}")
    say("     min eigenvalues at n=5 (float, information only):",
        {f"{a}:{b}": round(float(v), 4) for (a, b), v in neg5.items()})
    check("3.control_coefficient_test", not strictly_pos(positive_parts((n_s - 7) ** 2 + K(1))[0]),
          "a polynomial with mixed signs in s is flagged")


# ================================================================ 4. operator-norm reduction, numerics
def herm(X):
    return X.conj().transpose(0, 2, 1) if X.ndim == 3 else X.conj().T


def S5_subset(A):
    """Sum over injective 5-tuples via subsets: F[S] = sum over orderings of S."""
    n, d = A.shape[0], A.shape[1]
    layer = {0: np.eye(d, dtype=complex)}
    for _ in range(5):
        nxt = {}
        for S, M in layer.items():
            for i in range(n):
                if not S >> i & 1:
                    T = S | 1 << i
                    v = M @ A[i]
                    if T in nxt:
                        nxt[T] += v
                    else:
                        nxt[T] = v
        layer = nxt
    return sum(layer.values())


def bvec(t, A, Ak, O, n):
    """Numerical versions of the raw words; std words return an (N,d,d) array."""
    B = A[O]
    p = B.sum(0)
    if t == "a":
        return p
    if t == "1a":
        return Ak @ p
    if t == "a1":
        return p @ Ak
    if t == "ab":
        return p @ p - np.einsum("aij,ajk->ik", B, B)
    if t == "":
        return np.eye(A.shape[1], dtype=complex)
    if t == "x":
        return B.copy()
    if t == "1x":
        return Ak @ B
    if t == "x1":
        return B @ Ak
    if t == "xy":
        return B @ (p - B)
    if t == "yx":
        return (p - B) @ B
    raise ValueError(t)


_ev = {}


def factors(sg, b, n):
    if (sg, b, n) not in _ev:
        perm, L, D = FAC[sg, b]
        o = out[sg][b]
        Lv = np.array([[float(parse(e, F(n))) for e in row] for row in o["L_full"]])
        Dv = np.array([float(parse(e, F(n))) for e in o["D_full"]])
        _ev[sg, b, n] = (perm, Lv, Dv, float(grams(sg, F(n))["A0_sym2" if b[1] == "0" else "A1_sym2"][0][0]))
    return _ev[sg, b, n]


_quad = {}


def certificate_sum(sg, A):
    """Sum of all LDL^T squares; returns (matrix, smallest eigenvalue over all summands)."""
    n, d = A.shape[:2]
    tot = np.zeros((d, d), complex)
    mins = [0.0]

    def add(M):
        nonlocal tot
        tot = tot + M
        mins.append(np.linalg.eigvalsh((M + herm(M)) / 2)[0])
    A0 = np.eye(d) - A.sum(0)
    for k in range(-1, n):
        Ak = A0 if k < 0 else A[k]
        O = [i for i in range(n) if i != k]
        N = len(O)
        w = 1.0 if k < 0 else 1.0 / n
        pre = "A0" if k < 0 else "A1"
        perm, L, D, q_ = factors(sg, pre + "_triv", n)
        e = [bvec(EXPECT[pre + "_triv"][i], A, Ak, O, n) for i in perm]
        for r in range(len(D)):
            if D[r]:
                g = sum(L[i, r] * e[i] for i in range(len(D)))
                add(w * D[r] * herm(g) @ Ak @ g)
        perm, L, D, _ = factors(sg, pre + "_std", n)
        e = [bvec(EXPECT[pre + "_std"][i], A, Ak, O, n) for i in perm]
        e = [x - x.mean(0) for x in e]
        for r in range(len(D)):
            if D[r]:
                g = sum(L[i, r] * e[i] for i in range(len(D)))
                add(w / (N - 1) * D[r] * (herm(g) @ Ak @ g).sum(0))
        if N not in _quad:
            _quad[N] = np.array(list(itertools.permutations(range(N), 4)))
        Q = _quad[N]
        B = A[O]
        diff = B[:, None] - B[None]
        X, Y = diff[Q[:, 0], Q[:, 2]], diff[Q[:, 1], Q[:, 3]]
        f = X @ Y + Y @ X
        g = (Ak @ f).reshape(-1, d)
        add(w * q_ / (N * (N - 1) * (N - 2) * (N - 3)) * (f.reshape(-1, d).conj().T @ g))
    return tot, min(mins)


if PART == "ldlt":
    rng = np.random.default_rng(20261221)
    errmax, mineig, trials, normbad, herr, powerr, rmax = 0.0, 0.0, 0, 0, 0.0, 0.0, [0.0, 0.0]
    for n in (6, 7, 8, 10, 12):
        for d in (1, 2, 3, 5):
            for rep in range(6):
                rank = d if rep % 2 == 0 else 1
                Zr = rng.normal(size=(n, d, rank)) + 1j * rng.normal(size=(n, d, rank))
                A = Zr @ herm(Zr)
                if rep >= 4:                       # A_0 = 0 exactly up to rounding: normalised frame
                    ev, U = np.linalg.eigh(A.sum(0))
                    H = (U / np.sqrt(ev)) @ U.conj().T
                    A = H @ A @ H
                    A = (A + herm(A)) / 2
                elif rep >= 2:                     # A_0 >= 0 singular
                    A = A / np.linalg.norm(A.sum(0), 2)
                else:                              # A_0 > 0
                    A = A / np.linalg.norm(A.sum(0), 2) * rng.uniform(0.3, 0.95)
                S = S5_subset(A)
                c = 1.0
                for i in range(5):
                    c *= (n - i) / n
                herr = max(herr, np.abs(S - herm(S)).max())
                for sg in "UL":
                    M, me = certificate_sum(sg, A)
                    errmax = max(errmax, np.abs(M - (c * np.eye(d) - EPS[sg] * S)).max())
                    mineig = min(mineig, me)
                P = A.sum(0)
                pn_ = np.linalg.norm(P, 2)
                powerr = max(powerr, abs(np.linalg.norm(np.linalg.matrix_power(P, 5), 2) - pn_ ** 5))
                ev = np.linalg.eigvalsh((S + herm(S)) / 2) / (c * pn_ ** 5)
                rmax = [max(rmax[0], ev[-1]), max(rmax[1], -ev[0])]
                normbad += np.abs(ev).max() > 1 + 1e-12
                trials += 1
    check("4.numeric_identity_error", errmax < 1e-13, f"{trials} complex tuples x 2 signs, max error {errmax:.2e}")
    check("4.numeric_summands_psd", mineig > -1e-13, f"smallest eigenvalue of any LDL^T summand {mineig:.2e}")
    check("4.numeric_norm_inequality", normbad == 0, f"max R_+ {rmax[0]:.6f}, max R_- {rmax[1]:.6f} (random, not a search)")
    check("4.S5_hermitian_and_norm_pow5", herr < 1e-13 and powerr < 1e-13, f"{herr:.1e} {powerr:.1e}")
    # S5 routine against literal enumeration, exact equality case, n = 5 sanity
    A = np.array([[[complex(*z) for z in r] for r in M] for M in A5]) / 46
    S = S5_subset(A)
    lit = np.array([[complex(*z) for z in r] for r in S5]) / 46.0 ** 5
    check("4.S5_routine_vs_exact", np.abs(S - lit).max() < 1e-14 and -np.linalg.eigvalsh(S)[0] / 0.0384 > 1.0222)
    ok = True
    for n in (6, 9, 12):
        A = np.array([np.eye(2) / n] * n, complex)
        M, _ = certificate_sum("U", A)
        ok &= np.abs(M).max() < 1e-13
    check("4.equality_case_U", ok, "A_i = I/n gives 0 = 0: U5 is sharp")
    # reversal is an involution on injective 5-tuples
    tup = set(itertools.permutations(range(6), 5))
    check("4.reversal_bijection", {t[::-1] for t in tup} == tup)


bad = [k for k, v in RESULTS.items() if not v]
say(f"TOTAL {len(RESULTS)} checks, {len(bad)} failed {bad}")
say("RESULT", "PASS" if not bad else "FAIL")
_timer.cancel()
sys.exit(1 if bad else 0)
