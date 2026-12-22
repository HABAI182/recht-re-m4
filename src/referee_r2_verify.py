"""Referee 2 verifier (independent; imports nothing from src/).

Inputs: workspace/ldlt_exact.json, workspace/certificate_exact.json only.

Own exact arithmetic: polynomials in s = n-4 are integer lists (low degree first);
rational functions are pairs (num, den) of such lists.  No CAS is used anywhere.

A  statement constants and tuple counts
B  L D L^T = G in Q(n), denominators, pivots, elementary positivity
C  LDL^T-expanded identity straight from (L, D), G never used:
   C1 literal free-algebra expansion, n = 4..7
   C2 symbolic in n, all word patterns of length <= 5, as rational functions of s
   C3 the same coefficients at many integers n, compared with a proved degree bound
   C4 negative controls
D  matrices: d = 1, 2, 3, 5, edge cases, Zhao's quadruple, each summand PSD
"""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import ast, copy, itertools, json, math, random, sys, time
from collections import defaultdict
from fractions import Fraction as Fr
from functools import lru_cache
from math import gcd
import numpy as np

T0 = time.time()
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LOGF = open(os.path.join(ROOT, "workspace", "logs", "referee_r2_verify.log"), "w", encoding="utf-8")
FAILS = []


def say(*a):
    m = f"[{time.time()-T0:6.1f}s] " + " ".join(str(x) for x in a)
    print(m, flush=True)
    LOGF.write(m + "\n"); LOGF.flush()


def check(ok, name):
    say(("PASS  " if ok else "FAIL  ") + name)
    if not ok:
        FAILS.append(name)
    return ok


# ---------------------------------------------------------------- polynomials in s
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def padd(a, b, c=1):
    r = [0] * max(len(a), len(b))
    for i, x in enumerate(a): r[i] += x
    for i, x in enumerate(b): r[i] += c * x
    return trim(r)


def pmul(a, b):
    if not a or not b: return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] += x * y
    return trim(r)


def pev(p, s):
    r = 0
    for c in reversed(p): r = r * s + c
    return r


def prim(p):
    g = 0
    for c in p: g = gcd(g, c)
    if g == 0: return []
    if p[-1] < 0: g = -g
    return [c // g for c in p]


def pgcd(a, b):
    a, b = prim(a), prim(b)
    while b:
        r = list(a)
        while len(r) >= len(b):
            lr, lb = r[-1], b[-1]
            g = gcd(lr, lb); k = len(r) - len(b)
            r = [c * (lb // g) for c in r]
            for i, y in enumerate(b): r[i + k] -= (lr // g) * y
            r = trim(r)
        a, b = b, prim(r)
    return a


def pdivexact(a, b):
    a = list(a); q = [Fr(0)] * max(0, len(a) - len(b) + 1)
    a = [Fr(x) for x in a]
    for k in range(len(a) - len(b), -1, -1):
        q[k] = a[k + len(b) - 1] / b[-1]
        for i, y in enumerate(b): a[i + k] -= q[k] * y
    assert not any(a)
    assert all(x.denominator == 1 for x in q)
    return trim([int(x) for x in q])


class RF:
    """rational function of s; equality is exact cross-multiplication"""
    __slots__ = ("p", "q")

    def __init__(self, p, q=None, red=True):
        q = [1] if q is None else q
        assert q, "zero denominator"
        if not p: p, q = [], [1]
        elif red:
            g = pgcd(p, q)
            if len(g) > 1: p, q = pdivexact(p, g), pdivexact(q, g)
            c = 0
            for x in p + q: c = gcd(c, x)
            if q[-1] < 0: c = -c
            p, q = [x // c for x in p], [x // c for x in q]
        self.p, self.q = p, q

    @staticmethod
    def of(x):
        if isinstance(x, RF): return x
        x = Fr(x); return RF(trim([x.numerator]), [x.denominator], False)

    def __add__(a, b):
        b = RF.of(b)
        if not a.p: return b
        if not b.p: return a
        return RF(padd(pmul(a.p, b.q), pmul(b.p, a.q)), pmul(a.q, b.q))
    __radd__ = __add__
    def __neg__(a): return RF([-x for x in a.p], a.q, False)
    def __sub__(a, b): return a + (-RF.of(b))
    def __rsub__(a, b): return RF.of(b) + (-a)
    def __mul__(a, b):
        b = RF.of(b); return RF(pmul(a.p, b.p), pmul(a.q, b.q))
    __rmul__ = __mul__
    def __truediv__(a, b):
        b = RF.of(b); return RF(pmul(a.p, b.q), pmul(a.q, b.p))
    def __rtruediv__(a, b): return RF.of(b) / a
    def __eq__(a, b): return not (a - b).p
    def __bool__(a): return bool(a.p)
    def at(a, n): return Fr(pev(a.p, n - 4), pev(a.q, n - 4))


NN = RF([4, 1])                      # n = s + 4
DIVISORS = []                        # every divisor literally written in a JSON string


def parse(txt):
    def ev(t):
        if isinstance(t, ast.Expression): return ev(t.body)
        if isinstance(t, ast.Constant) and type(t.value) is int: return RF.of(t.value)
        if isinstance(t, ast.Name) and t.id == "n": return NN
        if isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.USub): return -ev(t.operand)
        if isinstance(t, ast.BinOp):
            if isinstance(t.op, ast.Pow):
                b, r = ev(t.left), RF.of(1)
                for _ in range(t.right.value): r = r * b
                return r
            a, b = ev(t.left), ev(t.right)
            if isinstance(t.op, ast.Add): return a + b
            if isinstance(t.op, ast.Sub): return a - b
            if isinstance(t.op, ast.Mult): return a * b
            if isinstance(t.op, ast.Div):
                DIVISORS.append((ast.unparse(t.right), b)); return a / b
        raise ValueError(ast.dump(t))
    return ev(ast.parse(txt, mode="eval"))


def posco(p):  # nonnegative Taylor coefficients at s=0 and positive value at s=0
    return bool(p) and all(c >= 0 for c in p) and p[0] > 0


# ================================================================ A
say("=== A. Statement constants")
ok = True
for n in range(4, 10):
    cnt = sum(1 for t in itertools.product(range(n), repeat=4) if len(set(t)) == 4)
    ok &= cnt == n*(n-1)*(n-2)*(n-3) == math.factorial(n)//math.factorial(n-4)
check(ok, "A1 #distinct ordered 4-tuples = n(n-1)(n-2)(n-3) = n!/(n-4)!, enumerated n=4..9")
CN = NN*(NN-1)*(NN-2)*(NN-3) / (NN*NN*NN*NN)
check(all(CN.at(n) == Fr(n*(n-1)*(n-2)*(n-3), n**4) for n in range(4, 50)), "A2 c_n")
check(sum(1 for t in itertools.permutations(range(6), 4)) == 360 and
      set(itertools.permutations(range(6), 4)) == {t[::-1] for t in itertools.permutations(range(6), 4)},
      "A3 distinct tuples closed under reversal (S_4 self-adjoint)")

# ================================================================ B
say("=== B. LDL^T blocks")
LD = json.load(open(os.path.join(ROOT, "workspace", "ldlt_exact.json"), encoding="utf-8"))
CE = json.load(open(os.path.join(ROOT, "workspace", "certificate_exact.json"), encoding="utf-8"))
NAMES = [f"{s}:{b}" for s in "UL" for b in ("A0_triv", "A0_std", "A0_sym2", "A1_triv", "A1_std", "A1_sym2")]
check(sorted(CE) == sorted(NAMES) and sorted(k for k in LD if k[0] != "_") == sorted(NAMES), "B0 exactly the 12 blocks")
TY = {"A0_triv": ["", "ab"], "A0_std": ["xy", "yx"], "A0_sym2": ["sym2"],
      "A1_triv": ["", "a", "1a", "a1", "ab"], "A1_std": ["x", "1x", "x1", "xy", "yx"], "A1_sym2": ["sym2"]}
LL, DD = {}, {}       # L rows indexed by ORIGINAL type index
hard = []
for nm in NAMES:
    b = LD[nm]; m = len(b["types"]); perm = b["perm"]
    DIVISORS.clear()
    Lm = [[parse(x) for x in r] for r in b["L"]]; Dm = [parse(x) for x in b["D"]]
    lit = list(DIVISORS)
    G = [[parse(x) for x in r] for r in CE[nm]["gram"]]
    okk = b["types"] == CE[nm]["types"] == TY[nm[2:]] and sorted(perm) == list(range(m))
    okk &= b["perm_types"] == [b["types"][i] for i in perm]
    okk &= all(G[i][j] == G[j][i] and G[i][j] == parse(b["gram"][i][j]) for i in range(m) for j in range(m))
    okk &= all(Lm[i][i] == 1 for i in range(m)) and all(not Lm[i][j] for i in range(m) for j in range(i+1, m))
    ldl = all(sum((Lm[i][r]*Dm[r]*Lm[j][r] for r in range(m)), RF.of(0)) == G[perm[i]][perm[j]]
              for i in range(m) for j in range(m))
    # literal divisors, as printed (no cancellation helps): polynomial, all coeffs >=0, const >0
    dens = all(len(v.q) == 1 and v.q[0] > 0 and posco(v.p) for _, v in lit)
    dens &= all(posco(x.q) for r in Lm for x in r) and all(posco(x.q) for x in Dm)
    # telemetry polynomials in the file agree with D
    tele = all(RF(trim(t["num"]), t["den"]) == Dm[r] and posco(t["den"]) for r, t in enumerate(b["D_in_s"]))
    st = []
    for r, x in enumerate(Dm):
        if not x: st.append("0")
        elif posco(x.p): st.append(f"+ (deg {len(x.p)-1}/{len(x.q)-1})")
        elif all(c >= 0 for c in x.p): st.append(f">=0, root at s=0 (deg {len(x.p)-1}/{len(x.q)-1})")
        else: st.append("MIXED"); hard.append((nm, r, x))
    rank = sum(1 for x in Dm if x)
    ker = True
    if b["kernel"]:
        v = [parse(x) for x in b["kernel"]]
        ker = all(not sum((G[i][j]*v[j] for j in range(m)), RF.of(0)) for i in range(m)) and any(v)
    check(okk and ldl and dens and tele and ker and rank == b["rank"],
          f"B {nm}: L D L^T = G, {len(lit)} literal divisors > 0, pivots {st}, rank {rank}")
    inv = {p: i for i, p in enumerate(perm)}
    LL[nm] = [[Lm[inv[i]][r] for r in range(m) if Dm[r]] for i in range(m)]
    DD[nm] = [x for x in Dm if x]
check(len(hard) == 1 and hard[0][:2] == ("L:A0_triv", 1), "B13 only pivot with a negative Taylor coefficient: L:A0_triv #2")
p = hard[0][2].p
check(p == [911, 2288, -1534, 400, 175], f"B14 its numerator is p(s) = {p}")
# p = 175 s^4 + s q(s) + 911,  1600 q = (800 s - 1534)^2 + 1307644
q = [2288, -1534, 400]
check(padd(padd([0, 0, 0, 0, 175], pmul([0, 1], q)), [911]) == p and
      [1600*c for c in q] == padd(pmul([-1534, 800], [-1534, 800]), [1307644]),
      "B15 short certificate: p = 175 s^4 + s(400 s^2 - 1534 s + 2288) + 911, "
      "1600(400 s^2-1534 s+2288) = (800 s-1534)^2 + 1307644")
h = Fr(767, 400)
check([Fr(911), Fr(326911, 400) + 400*h*h, -800*h, 400, 175] == p, "B16 the certificate stored in the JSON is also correct")
check(all(x.at(n) >= 0 for nm in NAMES for x in DD[nm] for n in range(4, 200)), "B17 spot values D_r(n) >= 0, n=4..199")
sz = max((max(abs(c) for c in x.p + x.q), nm) for nm in NAMES for x in DD[nm] + [y for r in LL[nm] for y in r])
say("      largest reduced integer coefficient in s:", sz)

# ================================================================ C
# weights: w_k / (..), sym2 weights w_k/(N_k)_4 combined with D (q_1 has the factor n-4)
def fall(a, m):
    r = 1
    for i in range(m): r = r * (a - i)
    return r


# ---------------- C1 literal expansion
def types_words(k, n, x=None):
    """list of e_i as {word: int}, letters 1..n, special letter k (0 = none); literal loops"""
    O = [i for i in range(1, n+1) if i != k]
    if x is None:
        r = {"": {(): 1}, "ab": {(a, b): 1 for a in O for b in O if a != b}, "a": {(a,): 1 for a in O}}
        if k: r["1a"] = {(k, a): 1 for a in O}; r["a1"] = {(a, k): 1 for a in O}
        return r
    r = {"xy": {(x, y): 1 for y in O if y != x}, "yx": {(y, x): 1 for y in O if y != x}, "x": {(x,): 1}}
    if k: r["1x"] = {(k, x): 1}; r["x1"] = {(x, k): 1}
    return r


def sandwich(acc, h, k, coef, n):
    """acc += coef * h^* A_k h with A_0 = 1 - sum A_i"""
    it = list(h.items())
    for u, cu in it:
        ur = u[::-1]
        for v, cv in it:
            c = coef*cu*cv
            if k: acc[ur+(k,)+v] += c
            else:
                acc[ur+v] += c
                for j in range(1, n+1): acc[ur+(j,)+v] -= c


def comb(cs, es):
    h = defaultdict(int)
    for c, e in zip(cs, es):
        if c:
            for w, y in e.items(): h[w] += c*y
    return {w: y for w, y in h.items() if y}


def expand(sg, n, Lt, Dt):
    acc = defaultdict(Fr)
    def add(h, k, coef):       # clear denominators to keep the products integral
        den = 1
        for y in h.values(): den = den*Fr(y).denominator//gcd(den, Fr(y).denominator)
        hi = {w: int(Fr(y)*den) for w, y in h.items()}
        loc = defaultdict(int); sandwich(loc, hi, k, 1, n)
        f = coef/den**2
        for w, y in loc.items():
            if y: acc[w] += f*y
    for k in range(n+1):
        B = "A1" if k else "A0"; w = Fr(1, n) if k else Fr(1)
        O = [i for i in range(1, n+1) if i != k]; N = len(O)
        nm = f"{sg}:{B}_triv"; E = types_words(k, n); es = [E[t] for t in TY[B+"_triv"]]
        for r, d in enumerate(Dt[nm]):
            add(comb([row[r].at(n) for row in Lt[nm]], es), k, w*d.at(n))
        nm = f"{sg}:{B}_std"; per = {x: types_words(k, n, x) for x in O}
        for r, d in enumerate(Dt[nm]):
            cs = [row[r].at(n) for row in Lt[nm]]
            hx = {x: comb(cs, [per[x][t] for t in TY[B+"_std"]]) for x in O}
            mean = defaultdict(Fr)
            for x in O:
                for wd, y in hx[x].items(): mean[wd] += y/N
            for x in O:
                hh = defaultdict(Fr, hx[x])
                for wd, y in mean.items(): hh[wd] -= y
                add({a: b for a, b in hh.items() if b}, k, w*d.at(n)/(N-1))
        if N >= 4:
            nm = f"{sg}:{B}_sym2"; loc = defaultdict(int)
            for x, y, z, t in itertools.permutations(O, 4):
                f = defaultdict(int)
                for a, sa in ((x, 1), (z, -1)):
                    for b, sb in ((y, 1), (t, -1)): f[(a, b)] += sa*sb; f[(b, a)] += sa*sb
                sandwich(loc, f, k, 1, n)
            c = w*Dt[nm][0].at(n)*Lt[nm][0][0].at(n)**2/(N*(N-1)*(N-2)*(N-3))
            for wd, y in loc.items():
                if y: acc[wd] += c*y
    return {a: b for a, b in acc.items() if b}


def target(sg, n):
    e = 1 if sg == "U" else -1
    t = {(): Fr(n*(n-1)*(n-2)*(n-3), n**4)}
    for i in itertools.permutations(range(1, n+1), 4): t[i] = Fr(-e)
    return t


say("=== C1. Literal free-algebra expansion of sum w_k d_r h^* A_k h (from L, D only)")
for n in (4, 5, 6, 7):
    for sg in "UL":
        check(expand(sg, n, LL, DD) == target(sg, n), f"C1 n={n} {sg}: exact equality in Q<A_1..A_n>")


# ---------------- C2/C3 coefficient of one word pattern; generic over the coefficient ring
def cf(t, k, x, u):
    """coefficient of word u (letters in {1..n}) in the unhatted element of type t; x may be the generic 'g'"""
    if any(c == k for c in u):
        if t in ("1a", "1x"):
            return int(len(u) == 2 and u[0] == k and u[1] != k and (t == "1a" or u[1] == x))
        if t in ("a1", "x1"):
            return int(len(u) == 2 and u[1] == k and u[0] != k and (t == "a1" or u[0] == x))
        return 0
    if t == "": return int(len(u) == 0)
    if t == "a": return int(len(u) == 1)
    if t == "ab": return int(len(u) == 2 and u[0] != u[1])
    if t == "x": return int(len(u) == 1 and u[0] == x)
    if t == "xy": return int(len(u) == 2 and u[0] != u[1] and u[0] == x)
    if t == "yx": return int(len(u) == 2 and u[0] != u[1] and u[1] == x)
    return 0


def fc(tup, u):
    x, y, z, t = tup; s = 0
    for a, sa in ((x, 1), (z, -1)):
        for b, sb in ((y, 1), (t, -1)): s += sa*sb*(int(u == (a, b)) + int(u == (b, a)))
    return s


@lru_cache(None)
def sym_counts(u, v, letters):
    """{g: signed count} : sum over 4-tuples whose non-generic slots are concrete letters, g generic slots"""
    out = defaultdict(int)
    if len(u) != 2 or len(v) != 2: return {}
    for tup in itertools.product(list(letters) + ["g0", "g1", "g2", "g3"], repeat=4):
        # generic slot i must carry its own name g_i (all generics are distinct unnamed letters)
        if any(isinstance(c, str) and c != f"g{i}" for i, c in enumerate(tup)): continue
        con = [c for c in tup if not isinstance(c, str)]
        if len(set(con)) != len(con): continue
        val = fc(tup, u)*fc(tup, v)
        if val: out[4-len(con)] += val
    return dict(out)


class Ctx:
    def __init__(self, sg, Lt, Dt, n, conv, skip_sym1=False):
        self.n = n; self.sg = sg; self.skip = skip_sym1
        self.L = {b: [[conv(x) for x in r] for r in Lt[f"{sg}:{b}"]] for b in TY}
        self.D = {b: [conv(x) for x in Dt[f"{sg}:{b}"]] for b in TY}


def split_coef(C, k, u, v, letters):
    """coefficient contributed by h^* [A_k] h with left word u (already reversed) and right word v"""
    n = C.n; B = "A1" if k else "A0"; N = n-1 if k else n
    con = tuple(sorted(set(letters) - {k})); free = N-len(con)
    tot = 0
    L, D = C.L[B+"_triv"], C.D[B+"_triv"]; ty = TY[B+"_triv"]
    for r in range(len(D)):
        a = sum(L[i][r]*cf(t, k, None, u) for i, t in enumerate(ty) if cf(t, k, None, u))
        if not a: continue
        b = sum(L[i][r]*cf(t, k, None, v) for i, t in enumerate(ty) if cf(t, k, None, v))
        if b: tot = tot + D[r]*a*b
    L, D = C.L[B+"_std"], C.D[B+"_std"]; ty = TY[B+"_std"]
    for r in range(len(D)):
        def hv(x, wd): return sum(L[i][r]*cf(t, k, x, wd) for i, t in enumerate(ty) if cf(t, k, x, wd))
        a = [hv(x, u) for x in con]; b = [hv(x, v) for x in con]
        ag, bg = hv("g", u), hv("g", v)          # a letter occurring nowhere in the word
        ma = (sum(a) + free*ag)/N if not isinstance(N, int) else Fr(1, N)*(sum(a)+free*ag)
        mb = (sum(b) + free*bg)/N if not isinstance(N, int) else Fr(1, N)*(sum(b)+free*bg)
        s = free*(ag-ma)*(bg-mb)
        for p_, q_ in zip(a, b): s = s + (p_-ma)*(q_-mb)
        if s: tot = tot + D[r]*s/(N-1)
    if len(u) == 2 and len(v) == 2 and not (k and C.skip):
        cnt = 0
        for g, c in sym_counts(u, v, con).items(): cnt = cnt + c*fall(free, g)
        if cnt: tot = tot + C.D[B+"_sym2"][0]*C.L[B+"_sym2"][0][0]*C.L[B+"_sym2"][0][0]*cnt/fall(N, 4)
    return tot


def word_coef(C, w):
    letters = set(w); n = C.n; tot = 0
    wk = 1/n if not isinstance(n, int) else Fr(1, n)
    memo = {}
    for p_ in range(len(w)+1):                      # A_0 -> 1
        if p_ <= 2 and len(w)-p_ <= 2:
            tot = tot + split_coef(C, 0, w[:p_][::-1], w[p_:], letters)
    for p_ in range(len(w)):                        # A_0 -> -A_j, and A_k with k = w[p]
        if p_ <= 2 and len(w)-p_-1 <= 2:
            u, v = w[:p_][::-1], w[p_+1:]
            tot = tot - split_coef(C, 0, u, v, letters) + wk*split_coef(C, w[p_], u, v, letters)
    return tot


def patterns(L=5):
    out = [()]
    def rec(w):
        if len(w) == L: return
        for c in range(1, max(w, default=0)+2): out.append(w+(c,)); rec(w+(c,))
    rec(()); return out


PAT = patterns()
check(len(PAT) == 1+1+2+5+15+52, f"C2.0 {len(PAT)} set-partition patterns of length 0..5")


def want(sg, w, cn):
    if w == (): return cn
    if len(w) == 4 and len(set(w)) == 4: return -1 if sg == "U" else 1
    return 0


say("=== C2. Symbolic identity in Q(n), all patterns, from L and D")
for sg in "UL":
    C = Ctx(sg, LL, DD, NN, lambda x: x)
    bad = [w for w in PAT if RF.of(word_coef(C, w)) - want(sg, w, CN)]
    check(not bad, f"C2 {sg}: all 76 coefficients of RHS - (c_n - eps S_4) vanish in Q(n)")

# ---------------- C3: many integers + rigorous degree bound
say("=== C3. Evaluation at many integers with a degree bound")
def lcm_poly(ps):
    r = [1]
    for p_ in ps:
        g = pgcd(r, p_) if len(p_) > 1 and len(r) > 1 else [1]
        r = pmul(r, pdivexact(prim(p_), g)) if len(p_) > 1 else r
    return r


for sg in "UL":
    # every contribution = D_r L_ir L_jr * weight(n) * count(n).
    # deg = (deg num - deg den) bound: count/weight contributes <= 0 net growth except count <= 1 (std), <= 4-4=0 (sym2)
    dl, growth = [[0, 1]], 0
    dens = []
    for b in TY:
        L, D = LL[f"{sg}:{b}"], DD[f"{sg}:{b}"]
        for r, d in enumerate(D):
            dm = lcm_poly([L[i][r].q for i in range(len(L)) if L[i][r]])
            dens.append(pmul(d.q, pmul(dm, dm)))
            gr = max(len(L[i][r].p)-len(L[i][r].q) for i in range(len(L)) if L[i][r])
            growth = max(growth, len(d.p)-len(d.q)+2*gr)
    # explicit weight denominators: n (w_k); n^2(n-1), (n-1)^2(n-2) (hats, std); n..(n-3); (n-1)..(n-4); n^4 (c_n)
    W = [1]
    for root, e in ((0, 4), (1, 3), (2, 1), (3, 1), (4, 1)):
        for _ in range(e): W = pmul(W, [4-root, 1])
    Q = pmul(lcm_poly(dens), W)
    # numerator degree <= deg Q + growth + 1  (std sum over x has <= 'free' ~ n terms; divided weights only lower it)
    bound = len(Q)-1 + max(growth, 0) + 1
    ns = range(5, 5+bound+1)
    assert all(pev(Q, n-4) != 0 for n in ns)
    good = True
    for n in ns:
        C = Ctx(sg, LL, DD, n, lambda x: x.at(n))
        cn = Fr(n*(n-1)*(n-2)*(n-3), n**4)
        good &= all(word_coef(C, w) == want(sg, w, cn) for w in PAT)
    C4 = Ctx(sg, LL, DD, 4, lambda x: x.at(4), skip_sym1=True)
    g4 = all(word_coef(C4, w) == want(sg, w, Fr(24, 256)) for w in PAT if len(set(w)) <= 4)
    check(good and g4, f"C3 {sg}: numerator degree <= {bound}; all 76 coefficients exact at the {len(ns)} integers "
                       f"n={ns[0]}..{ns[-1]}, and at n=4 with the k>=1 sym2 sum absent")

say("=== C4. Negative controls")
L2 = copy.copy(LL); L2["L:A1_std"] = [list(r) for r in LL["L:A1_std"]]; L2["L:A1_std"][1][0] = L2["L:A1_std"][1][0] + Fr(1, 10**9)
check(expand("L", 5, L2, DD) != target("L", 5), "C4a perturbing one L entry by 1e-9 is detected")
check(expand("U", 4, LL, DD) != target("L", 4), "C4b wrong sign of S_4 is detected")

# ================================================================ D
say("=== D. Matrices")
rng = np.random.default_rng(20261221)


def S4(A):
    return sum(A[i]@A[j]@A[k]@A[l] for i, j, k, l in itertools.permutations(range(len(A)), 4))


def FL(x, n): return float(x.at(n))


def summands(sg, A):
    """yield every PSD summand (label, matrix) of the LDL^T-expanded RHS"""
    n = len(A); d = A[0].shape[0]; I = np.eye(d, dtype=complex)
    X = [I-sum(A)] + list(A)
    for k in range(n+1):
        B = "A1" if k else "A0"; w = 1/n if k else 1.0
        O = [i for i in range(1, n+1) if i != k]; N = len(O); K = X[k]
        P = sum(X[i] for i in O); Q = sum(X[i]@X[i] for i in O)
        E = {"": I, "a": P, "1a": K@P, "a1": P@K, "ab": P@P-Q}
        nm = f"{sg}:{B}_triv"
        for r, dd in enumerate(DD[nm]):
            h = sum(FL(LL[nm][i][r], n)*E[t] for i, t in enumerate(TY[B+"_triv"]))
            yield (k, "triv", r), w*FL(dd, n)*h.conj().T@K@h
        nm = f"{sg}:{B}_std"; e = {}
        for x in O:
            M = X[x]; e[x] = {"x": M, "1x": K@M, "x1": M@K, "xy": M@(P-M), "yx": (P-M)@M}
        mean = {t: sum(e[x][t] for x in O)/N for t in e[O[0]]}
        for r, dd in enumerate(DD[nm]):
            for x in O:
                h = sum(FL(LL[nm][i][r], n)*(e[x][t]-mean[t]) for i, t in enumerate(TY[B+"_std"]))
                yield (k, "std", r, x), w*FL(dd, n)/(N-1)*h.conj().T@K@h
        if N >= 4:
            dd = FL(DD[f"{sg}:{B}_sym2"][0], n)/(N*(N-1)*(N-2)*(N-3))
            for x, y, z, t in itertools.permutations(O, 4):
                a, b = X[x]-X[z], X[y]-X[t]; f = a@b+b@a
                yield (k, "sym2", x, y, z, t), w*dd*f.conj().T@K@f


def rpsd(d, r, cx):
    g = rng.normal(size=(d, r)) + (1j*rng.normal(size=(d, r)) if cx else 0)
    return (g@g.conj().T).astype(complex)


stat = {"err": 0.0, "mineig": 0.0, "U": -9.0, "L": -9.0}


def run(A):
    n = len(A); d = A[0].shape[0]; c = n*(n-1)*(n-2)*(n-3)/n**4; S = S4(A); vals = {}
    lam = np.linalg.eigvalsh(S)
    stat["U"] = max(stat["U"], lam[-1]/c); stat["L"] = max(stat["L"], -lam[0]/c)
    for sg, e in (("U", 1), ("L", -1)):
        R = np.zeros((d, d), complex); m = 0.0
        for _, M in summands(sg, A):
            R += M; m = min(m, np.linalg.eigvalsh((M+M.conj().T)/2)[0])
        stat["err"] = max(stat["err"], np.abs(c*np.eye(d)-e*S-R).max()); stat["mineig"] = min(stat["mineig"], m)
        vals[sg] = R
    return S, vals


def norm1(A, t=1.0):
    l = np.linalg.eigvalsh(sum(A))[-1]
    return [t*a/l for a in A]


cnt = 0
for n in (4, 5, 6):
    for d in (1, 2, 3, 5):
        for t, cx in ((1.0, True), (0.7, True), (1.0, False)):
            for r in {1, max(1, d-1)}:
                A = [rpsd(d, r, cx) for _ in range(n)]
                run(norm1(A, t)); cnt += 1
                if d > 1 and r == 1:                      # A_0 = 0 exactly: congruence to sum = I
                    P = sum(A); wv, V = np.linalg.eigh(P)
                    if wv[0] > 1e-6*wv[-1]:
                        R = V@np.diag(wv**-.5)@V.conj().T
                        run([(R@a@R+(R@a@R).conj().T)/2 for a in A]); cnt += 1
check(stat["err"] < 1e-11 and stat["mineig"] > -1e-11 and stat["U"] < 1+1e-11 and stat["L"] < 1+1e-11,
      f"D1 {cnt} random tuples, n=4,5,6, d=1,2,3,5: max identity error {stat['err']:.1e}, min summand eigenvalue "
      f"{stat['mineig']:.1e}, ratios +{stat['U']:.4f} -{stat['L']:.4f}")
for n in (4, 5, 6):
    c = n*(n-1)*(n-2)*(n-3)/n**4
    ok = True
    for d in (1, 2, 3):
        I = np.eye(d, dtype=complex); Z = 0*I
        S, v = run([I/n]*n)
        ok &= np.abs(c*I-S).max() < 1e-13 and np.abs(v["U"]).max() < 1e-12 and np.abs(v["L"]-2*c*I).max() < 1e-12
        ok &= all(np.abs(M).max() < 1e-13 for _, M in summands("U", [I/n]*n))
        S, v = run([Z]*n); ok &= np.abs(S).max() == 0 and all(np.abs(v[s]-c*I).max() < 1e-13 for s in "UL")
        S, v = run([I]+[Z]*(n-1)); ok &= np.abs(S).max() == 0 and all(np.abs(v[s]-c*I).max() < 1e-12 for s in "UL")
    check(ok, f"D2 n={n}: A_i=I/n (U: LHS=RHS=0, every summand 0; L: 2c_n I), A=0, A_1=I others 0")

# exact scalar tests: the RHS evaluated with Fractions at d = 1
def scalar(sg, a):
    n = len(a); X = [1-sum(a)]+list(a); tot = Fr(0)
    for k in range(n+1):
        B = "A1" if k else "A0"; w = Fr(1, n) if k else Fr(1); K = X[k]
        O = [i for i in range(1, n+1) if i != k]; N = len(O); P = sum(X[i] for i in O); Q = sum(X[i]**2 for i in O)
        E = {"": 1, "a": P, "1a": K*P, "a1": K*P, "ab": P*P-Q}; nm = f"{sg}:{B}_triv"
        for r, dd in enumerate(DD[nm]):
            h = sum(LL[nm][i][r].at(n)*E[t] for i, t in enumerate(TY[B+"_triv"])); tot += w*dd.at(n)*K*h*h
        nm = f"{sg}:{B}_std"
        for r, dd in enumerate(DD[nm]):
            hx = [sum(LL[nm][i][r].at(n)*{"x": X[x], "1x": K*X[x], "x1": K*X[x], "xy": X[x]*(P-X[x]), "yx": X[x]*(P-X[x])}[t]
                      for i, t in enumerate(TY[B+"_std"])) for x in O]
            m = sum(hx)/N; tot += w*dd.at(n)/(N-1)*K*sum((y-m)**2 for y in hx)
        if N >= 4:
            tot += w*DD[f"{sg}:{B}_sym2"][0].at(n)/(N*(N-1)*(N-2)*(N-3))*K*sum(
                4*((X[x]-X[z])*(X[y]-X[t]))**2 for x, y, z, t in itertools.permutations(O, 4))
    return tot


random.seed(5); ok = True
for n in (4, 5, 6):
    for a in [[Fr(1, n)]*n, [Fr(0)]*n, [Fr(1)]+[Fr(0)]*(n-1)] + [[Fr(random.randint(0, 9), 50) for _ in range(n)] for _ in range(6)]:
        s4 = sum(a[i]*a[j]*a[k]*a[l] for i, j, k, l in itertools.permutations(range(n), 4)); c = Fr(n*(n-1)*(n-2)*(n-3), n**4)
        ok &= scalar("U", a) == c-s4 and scalar("L", a) == c+s4
check(ok, "D3 d=1 exact rational tests, including the three edge points")

# Zhao: four rank-one 2x2 matrices on the axes and diagonals of R^2, sum = I, equal weights 1/2
def ex_mul(a, b): return [[sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
hf, qt = Fr(1, 2), Fr(1, 4)
Zq = [[[hf, 0], [0, 0]], [[0, 0], [0, hf]], [[qt, qt], [qt, qt]], [[qt, -qt], [-qt, qt]]]
S = [[Fr(0)]*2 for _ in range(2)]
for t in itertools.permutations(range(4)):
    m = ex_mul(ex_mul(Zq[t[0]], Zq[t[1]]), ex_mul(Zq[t[2]], Zq[t[3]]))
    S = [[S[i][j]+m[i][j] for j in range(2)] for i in range(2)]
sm = [[sum(M[i][j] for M in Zq) for j in range(2)] for i in range(2)]
def zz(o):
    A, B_, C_, D_ = (Zq[i] for i in o)
    m = [[a+b for a, b in zip(r1, r2)] for r1, r2 in zip(ex_mul(B_, C_), ex_mul(C_, B_))]
    l = ex_mul(ex_mul(A, m), D_); r = ex_mul(ex_mul(D_, m), A)
    return max(abs(np.linalg.eigvalsh(np.array([[float(l[i][j]+r[i][j]) for j in range(2)] for i in range(2)]))))
best = max(zz(o) for o in itertools.permutations(range(4)))
check(S == [[Fr(-1, 16), 0], [0, Fr(-1, 16)]] and sm == [[1, 0], [0, 1]] and abs(best-(1+2**.5)/64) < 1e-12,
      f"D4 Zhao quadruple: sum = I, S_4 = -I/16 exactly, Zhang expression = {best*64:.6f}/64 = (1+sqrt2)/64")
Zf = [np.array([[float(x) for x in r] for r in M], complex) for M in Zq]
ok = True
for sg, e in (("U", 1), ("L", -1)):
    R = 0; mn = 0
    for _, M in summands(sg, Zf): R = R+M; mn = min(mn, np.linalg.eigvalsh((M+M.conj().T)/2)[0])
    ok &= np.abs(R-(24/256+e/16)*np.eye(2)).max() < 1e-14 and mn > -1e-14
check(ok, "D5 Zhao quadruple: U-sum = 5/32 I, L-sum = 1/32 I, every LDL^T summand PSD")

# singular P_1, homogeneous form, and ||P^4|| = ||P||^4
ok = True
for n in (4, 5):
    for d in (2, 3, 5):
        A = [np.pad(rpsd(d-1, 1, True), ((0, 1), (0, 1))) * 3.7 for _ in range(n)]
        P = sum(A); a = np.linalg.norm(P, 2)
        lhs = np.linalg.norm(S4(A), 2)/(n*(n-1)*(n-2)*(n-3)); P4 = np.linalg.matrix_power(P/n, 4)
        rhs = np.linalg.norm(P4, 2)
        ok &= lhs <= rhs*(1+1e-10) and abs(rhs-(a/n)**4) < 1e-10*rhs and abs(np.linalg.eigvalsh(P)[0]) < 1e-10*a
check(ok, "D6 singular P_1, unnormalised: norm inequality and ||(P_1/n)^4|| = ||P_1||^4/n^4")

say("OVERALL:", "PASS" if not FAILS else f"FAIL {FAILS}")
LOGF.close()
sys.exit(bool(FAILS))
