"""Certificate data for AutoMath/RechtReL7Core (m = 6 and m = 7).

For a uniform certificate pair (m{6,7}_uniform_cert_{L,U}.json) this script
  1. solves the frame identity (*) over Q(n) for the 14 matrices N_lambda(n): N = G^-1 M G^-1 / e (G = Gram matrix of the features,
     invertible, so the solution is unique); the solution is then checked on all 381 + 1519 ordered orbits;
  2. writes everything as integer polynomials in s = n - n0 and finds integer lower triangular T with T^t C T diagonally dominant
     for every coefficient matrix C;
  3. runs Python copies of the Lean checkers (checkSDD, starCheck, coefZ/targetZ, kerCheck, famsCheck, ratio) on that data.
     The copies follow the Lean definitions line by line and share no code with step 1;
  4. optionally writes the Lean data modules.

usage: l7_gen_lean.py [--m 6 7] [--n0 theorem|native] [--jobs 4] [--out FILE] [--emit DIR [--root NAME]] [--features FILE]
  theorem : both signs at n0 = 8 (m = 6) or 11 (m = 7), as needed for the norm inequality;  native : each side at its own threshold
Exit code 0 iff every check passes.  Polynomial arithmetic and block traces come from m7_referee_r2_verify.py (audited in step 12)."""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import argparse, json, sys, time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Fr
from math import gcd, lcm
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import m7_referee_r2_verify as R2
from m7_referee_r2_verify import PMat, Cert, Setup, SHAPES, block, delta, direct_sum, features, linfac, nlet, pm_mul, pmul, padd, prodlin, pscale, pshift, small_inverse, trim, canon, dyadic_T

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
THEOREM_N0 = {6: 8, 7: 11}
L = 3

# ================================================================ copies of the Lean definitions (RechtReL7Core)
def z_add(p, q):
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))]
def z_smul(c, p):
    return [c * a for a in p]
def z_mul(p, q):
    if not p:
        return []
    r = [0] * (len(p) + len(q))
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r
def z_ffact(a, k):
    r = [1]
    for i in range(k):
        r = z_mul([a - i, 1], r)
    return r
def z_shift(a, p):
    r = []
    for c in reversed(p):
        r = z_add([c], z_add(z_smul(a, r), [0] + r) if r else [0, 0])  # lengths as in Lean: mul [a, 1] [] is [0, 0]
    return r
def deg_le(D, N):
    return all(len(p) <= D for r in N for p in r)
def z_eqv(p, q):
    return all((p[i] if i < len(p) else 0) == (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q))))
def z_is_zero(p):
    return all(a == 0 for a in p)
def z_all_nonneg(p):
    return all(a >= 0 for a in p)
def z_is_pos(p):
    return bool(p) and p[0] > 0 and z_all_nonneg(p[1:])
def z_pow(p, k):
    r = [1]
    for _ in range(k):
        r = z_mul(p, r)
    return r

def canon_from(s, w):
    s, out = list(s), []
    for x in w:
        if x in s:
            out.append(s.index(x))
        else:
            out.append(len(s))
            s.append(x)
    return out
def rgs_from(length, k):
    if length == 0:
        return [[]]
    return [[x] + r for x in range(k + 1) for r in rgs_from(length - 1, k if x < k else k + 1)]
def code(u, v):
    c = 0
    for x in u:
        c = 8 * c + x + 1
    c *= 8
    for x in v:
        c = 8 * c + x + 1
    return c
def kval(t, b, u, v):
    w = canon_from(b, u + v)
    return t.get(code(w[:len(u)], w[len(u):]), [])

def dot(a, b):
    return sum(x * y for x, y in zip(a, b))
def check_sdd(k, C, T):
    """checkSDD k C T"""
    if len(C) != k or any(len(r) != k for r in C) or C != [list(c) for c in zip(*C)] or len(T) != k:
        return False
    if any(any(r[i + 1:]) or r[i] <= 0 for i, r in enumerate(T)):
        return False
    Tt = [[r[j] if j < len(r) else 0 for r in T] for j in range(k)]
    P = [[dot(r, c) for c in C] for r in Tt]
    B = [[dot(r, c) for c in Tt] for r in P]
    return all(sum(map(abs, r)) <= 2 * r[i] for i, r in enumerate(B))

def pick(u, pos):
    return [u[i] for i in pos if i < len(u)]
def gram_q(X, Y):
    if not X and not Y:
        return 0
    if not X or not Y or X[0] in Y[1:] or Y[0] in X[1:]:
        return None
    q = gram_q(X[1:], Y[1:])
    return None if q is None else q + (X[0] != Y[0])
def gram_z(a, X, Y):
    q = gram_q(X, Y)
    c = len(X)
    return [] if q is None else z_smul((-1) ** q * 2 ** c, z_ffact(a - (c + q), c - q))
def terms_z(a, u, v, tb, ta):
    r = []
    for c1, p1 in ta:
        X, t = pick(u, p1), []
        for c2, p2 in tb:
            t = z_add(z_smul(c2, gram_z(a, X, pick(v, p2))), t)
        r = z_add(z_smul(c1, t), r)
    return r
def star_rhs(a, b, u, v, fams):
    tot, pu, pv = [], canon_from(b, u), canon_from(b, v)
    for F in fams:
        part = []
        for f, row in zip(F["feats"], F["M"]):
            if f[0] != pu:
                continue
            for g, m in zip(F["feats"], row):
                if g[0] == pv:
                    part = z_add(z_mul(terms_z(a, u, v, g[1], f[1]), m), part)
        tot = z_add(z_mul(F["E"], part), tot)
    return tot
def star_check(t, D, fams, n0, h, u, v):
    b = list(range(h))
    return z_eqv(z_mul(D, kval(t, b, u, v)), star_rhs(n0 - h, b, u, v, fams))
def feat_wf(h, c, f):
    P = [pick(f[0], pos) for _, pos in f[1]]
    return all(len(p) == c and all(x >= h for x in p) and len(set(p)) == c for p in P)
def fams_check(h, n0, fams):
    return all(all(feat_wf(h, F["c"], f) for f in F["feats"]) and h + 2 * F["c"] <= n0 and z_all_nonneg(F["E"]) for F in fams)

def coef_z(t0, t1, w):
    r = []
    for i in range(len(w) + 1):
        u, v = w[:i][::-1], w[i:]
        if len(u) <= L and len(v) <= L:
            r = z_add(kval(t0, [], u, v), r)
        if v and len(u) <= L and len(v) - 1 <= L:
            r = z_add(z_add(kval(t1, [v[0]], u, v[1:]), z_smul(-1, kval(t0, [], u, v[1:]))), r)
    return r
def words_check(t0, t1, m, Q, R):
    n = bad = 0
    for l in range(2 * L + 2):
        for w in rgs_from(l, 0):
            n += 1
            bad += not z_eqv(coef_z(t0, t1, w), Q if not w else R if w == list(range(m)) else [])
    return n, bad
def ker_check(k, N, y):
    dotz = lambda r: __import__("functools").reduce(z_add, [z_mul(p, q) for p, q in zip(r, y)], [])
    return len(y) == k and z_is_pos(y[0]) and all(z_is_zero(dotz(N[i])) for i in range(k)) and \
        all(z_eqv(N[i][j], N[j][i]) for i in range(k) for j in range(i + 1, k))

# ================================================================ generation
def lean_features(sh, h):
    """the features of m7_referee_r2_verify in the form (pattern, [(coefficient, positions)]) with labels shifted by h"""
    out, groups = [], R2.group_elements(sh)
    for p, S, a in features(sh, h):
        lab = [x + h for x in p]                                     # the mark -1 becomes 0 when h = 1
        at = [lab.index(x + h) for x in S]
        terms = []
        for sig, co in sorted(groups[a].items()):
            pos = [None] * len(at)
            for i, x in enumerate(at):
                pos[sig[i]] = x
            terms.append((co, pos))
        out.append((lab, terms))
    return out

def frame_matrix(C, sh, h):
    """N_lambda(n) with K = sum_lambda sum_ab N_ab F_ab, and the kernel vector G y on the singular block"""
    st, fe = Setup(sh, h), features(sh, h)
    M, G = block(st, C.ker(h), fe, C.c, C.den), block(st, delta, fe)
    m, seen = len(fe), {}
    for i, (p, _, _) in enumerate(fe):
        seen.setdefault(p, []).append(i)
    groups = list(seen.values())
    assert not any(G.P[i][j] for i in range(m) for j in range(m) if fe[i][0] != fe[j][0])
    Gi = direct_sum([small_inverse(G.sub(g)) for g in groups], groups, m)
    p0, S0, a0 = fe[-1]
    def kF(u, v):
        if canon(v, ())[0] != p0:
            return []
        nm = {z: x for x, z in zip(v, p0) if x != -1}
        return st.F[tuple(next((jj for jj, tj in enumerate(S0) if nm[tj] == s), None) for s in S0), a0, a0]
    MF = block(st, kF, fe, only=(m - 1, m - 1))
    e1, e2 = linfac(MF.P[-1][-1]), linfac(G.P[-1][-1])
    ec, ed = MF.c * e1[0] / (G.c * e2[0]) ** 2, {}
    for d, s in ((e1[1], 1), (MF.den, -1), (e2[1], -2), (G.den, 2)):
        for j, x in d.items():
            ed[j] = ed.get(j, 0) + s * x
    N = pm_mul(pm_mul(Gi, M), Gi)
    N = PMat(N.P, N.c / ec, {j: N.den.get(j, 0) + ed.get(j, 0) for j in set(N.den) | set(ed)})
    y = None
    if C.side == "U" and h == 1 and sh == "0":                       # the vector n^-|w| is in the kernel of M
        y0 = [[0] * (3 - len(p)) + [1] for p, _, _ in fe]
        y = [R2.sum_polys([pmul(G.P[i][j], y0[j]) for j in range(m)]) for i in range(m)]
    return N, y

def coef_mats(P, n0, e):
    S = [[pshift([0] * e + p, n0) if p else [] for p in r] for r in P]
    D = max(len(p) for r in S for p in r)
    return S, [[[p[r] if r < len(p) else 0 for p in row] for row in S] for r in range(D)]
def sdd_all(Cs):
    Ts = []
    for C in Cs:                                                     # T depends on C only up to a positive factor
        g = 0
        for r in C:
            for x in r:
                g = gcd(g, x)
        res = dyadic_T([[x // g for x in r] for r in C]) if g else None
        if res is None or not check_sdd(len(C), C, res[0]):
            return None
        Ts.append(res[0])
    return Ts
def expansion(P, n0, emax=12):
    """least multiplier n^e with all coefficient matrices in s = n - n0 accepted; tried also with the point n0 split off"""
    pd = lambda Cs: all(R2.is_pd(C) for C in reversed(Cs))
    def least(a):
        for e in range(emax + 1):
            S, Cs = coef_mats(P, a, e)
            if pd(Cs):
                return e, S, Cs
        return None
    whole = least(n0)
    split = None
    if whole is None or whole[0] >= 3:                               # a high multiplier: look at one point plus a tail from n0 + 1
        tail = least(n0 + 1)
        if tail is not None and (whole is None or tail[0] < whole[0]) and R2.is_pd(coef_mats(P, n0, tail[0])[1][0]):
            split = tail
    if split:
        e, _, Cs = split
        S0, C0 = coef_mats(P, n0, e)
        return {"mode": "split", "e": e, "S": S0, "C": Cs, "T": sdd_all(Cs), "C0": C0[0], "T0": sdd_all([C0[0]]), "whole_e": whole and whole[0]}
    if whole is None:
        return None
    e, S, Cs = whole
    return {"mode": "single", "e": e, "S": S, "C": Cs, "T": sdd_all(Cs)}

def bits(Ms):
    return max([abs(x).bit_length() for M in Ms for r in M for x in r] or [0])

def task(arg):
    name, n0 = arg
    t0 = time.time()
    C = Cert(name)
    n0 = n0 or C.n0
    sig, checks, stats = C.sign, {}, {}
    out = {"cert": name, "m": C.m, "side": C.side, "sigma": sig, "n0": n0}
    # kernels as polynomials in s, over the common denominator Q = prod (n-j)^den / c
    lab = lambda w, h: [x + h for x in w]
    trees = []
    for h in (0, 1):
        trees.append({code(lab(u, h), lab(v, h)): pshift(p, n0) for (mk, u, v), p in C.k.items() if mk == h and p})
    Q = pscale(prodlin(C.den), C.L)
    num = pmul(Q, [0] * C.m + [1])
    for j in range(C.m):
        num = R2.pdivlin(num, j)
        assert num is not None
    Q, R = pshift(Q, n0), pshift(pscale(num, sig), n0)
    checks["ratio"] = z_eqv(z_mul(R, z_ffact(n0, C.m)), z_smul(sig, z_mul(Q, z_pow([n0, 1], C.m))))
    checks["Q_positive"] = z_is_pos(Q)
    nw, bad = words_check(trees[0], trees[1], C.m, Q, R)
    checks["words"] = bad == 0 and nw == 1156
    checks["words_reject_wrong_sign"] = words_check(trees[0], trees[1], C.m, Q, z_smul(-1, R))[1] > 0
    out["word_patterns"] = nw
    data = []
    for h in (0, 1):
        Ns, dens = {}, {}
        for sh in SHAPES:
            N, y = frame_matrix(C, sh, h)
            k = len(N.P)
            assert N.prefactor_positive(n0)
            g = 0
            if y is None:
                ex = expansion(N.P, n0)
                S = ex and ex["S"]
            else:
                ex = expansion([r[1:] for r in N.P[1:]], n0)
                S = ex and coef_mats(N.P, n0, ex["e"])[0]
            nm = ("Ak_" if h else "A0_") + sh
            ok = ex is not None and ex["T"] is not None and (ex["mode"] == "single" or ex["T0"] is not None)
            if ok and ex["mode"] == "split":                         # the coefficient matrices must be those of the shifted matrix
                sub = S if y is None else [r[1:] for r in S[1:]]
                sh1 = [[pshift(p, 1) for p in r] for r in sub]
                ok = all([[p[r] if r < len(p) else 0 for p in row] for row in sh1] == X for r, X in enumerate(ex["C"])) and \
                    max(len(p) for r in sh1 for p in r) <= len(ex["C"])
            if ok:                                                   # degLE also counts the trailing zeros left by ZPoly.shift
                sub = S if y is None else [r[1:] for r in S[1:]]
                if ex["mode"] == "split":
                    sub = [[z_shift(1, p) for p in r] for r in sub]
                    kk, D = len(sub), max(len(p) for r in sub for p in r)
                    while len(ex["C"]) < D:                          # zero matrices, accepted with T = 1
                        ex["C"].append([[0] * kk for _ in range(kk)])
                        ex["T"].append([[int(i == j) for j in range(kk)] for i in range(kk)])
                ok = deg_le(len(ex["C"]), sub) and all([[p[r] if r < len(p) else 0 for p in row] for row in sub] == X and check_sdd(len(X), X, ex["T"][r]) for r, X in enumerate(ex["C"]))
                checks["deg_" + nm] = ok
            checks["sdd_" + nm] = ok
            if not ok:
                out.update(checks=checks, ok=False)
                return out, None
            yy = None
            if y is not None:
                yy = [pshift(p, n0) for p in y]
                if yy[0][0] < 0:
                    yy = [z_smul(-1, p) for p in yy]
                for r in yy:
                    for x in r:
                        g = gcd(g, x)
                yy = [[x // g for x in p] for p in yy]
                checks["kernel_" + nm] = ker_check(k, S, yy)
            Cs, Ts = ex["C"], ex["T"]
            if ex["mode"] == "split":
                Cs, Ts = Cs + [ex["C0"]], Ts + ex["T0"]
            stats[nm] = {"size": len(Cs[0]), "features": k, "mode": ex["mode"], "n_power": ex["e"], "coefficient_matrices": len(Cs), "C_bits": bits(Cs), "T_bits": bits(Ts)}
            if ex.get("whole_e") is not None:
                stats[nm]["n_power_without_split"] = ex["whole_e"]
            den = dict(N.den)
            den[0] = den.get(0, 0) + ex["e"]
            Ns[sh], dens[sh] = (N.c, S, ex, yy, k), den
        den = dict(C.den)
        for d in dens.values():
            for j, e in d.items():
                den[j] = max(den.get(j, 0), e)
        cst = lcm(C.c.denominator, *[v[0].denominator for v in Ns.values()])
        cof = lambda c, d: pshift(pscale(prodlin({j: den[j] - d.get(j, 0) for j in den if den[j] - d.get(j, 0)}), int(c * cst)), n0)
        D = cof(C.c, C.den)
        fams = [{"c": sum(SHAPES[sh]), "sh": sh, "feats": lean_features(sh, h), "E": cof(Ns[sh][0], dens[sh]), "M": Ns[sh][1], "ex": Ns[sh][2], "y": Ns[sh][3]} for sh in SHAPES]
        g = 0
        for p in [D] + [F["E"] for F in fams]:
            for x in p:
                g = gcd(g, x)
        D = [x // g for x in D]
        for F in fams:
            F["E"] = [x // g for x in F["E"]]
        checks["D%d_positive" % h] = z_is_pos(D)
        checks["fams%d" % h] = fams_check(h, n0, fams)
        cnt = bad = 0
        for i in range(L + 1):
            for j in range(L + 1):
                for w in rgs_from(i + j, h):
                    cnt += 1
                    bad += not star_check(trees[h], D, fams, n0, h, w[:i], w[i:])
        checks["star%d" % h] = bad == 0 and cnt == (1519 if h else 381)
        E0 = fams[1]["E"]                                            # control: a changed scalar factor must be rejected
        fams[1]["E"] = z_add(E0, [1])
        checks["star%d_rejects_change" % h] = not all(star_check(trees[h], D, fams, n0, h, w[:2], w[2:]) for w in rgs_from(4, h))
        fams[1]["E"] = E0
        out["orbits_K%d" % h] = cnt
        data.append((D, fams))
    ncm = sum(s["coefficient_matrices"] for s in stats.values())
    out.update(blocks=stats, coefficient_matrices=ncm, max_C_bits=max(s["C_bits"] for s in stats.values()), max_T_bits=max(s["T_bits"] for s in stats.values()),
               K_bits=max(abs(x).bit_length() for t in trees for p in t.values() for x in p), kernel_polynomials=[len(t) for t in trees],
               mult_adds_sdd=2 * sum(s["coefficient_matrices"] * s["size"] ** 3 for s in stats.values()),
               checks=checks, ok=all(checks.values()), seconds=round(time.time() - t0, 1))
    return out, {"n0": n0, "trees": trees, "Q": Q, "R": R, "data": data}

# ================================================================ Lean output
HEAD = """module

public import AutoMath.RechtReL7Core.{imp}

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# {title}
-/

@[expose] public section

namespace {ns}
"""
LIGHT = HEAD.replace("-- Only the check for a copyright header is disabled.\nset_option linter.style.header false\n\n", "")     # no Mathlib, no such option
OPEN = "\nopen AutoMath.RechtReL7Core\n"
def wrap(s, width=98):
    """break a long literal at spaces"""
    out, line = [], ""
    for tok in s.replace("decide +kernel", "decide\0+kernel").split(" "):
        if line and len(line) + 1 + len(tok) > width:
            out.append(line)
            line = "  " + tok
        else:
            line = tok if not line else line + " " + tok
    return "\n".join(out + [line]).replace("\0", " ")
ints = lambda p: "[" + ", ".join(map(str, p)) + "]"
nest = lambda X, f: "[" + ", ".join(f(x) for x in X) + "]"
def features_file(path):
    s = LIGHT.format(imp="Defs", ns="AutoMath.RechtReL7Core", title="The fourteen families of features\n\n`featsH_mu` lists the features for the shape `(n - |mu|, mu)`, for words without marked letter\n(`H = 0`) and with one marked letter (`H = 1`). The label strings have length at most three.")
    for h in (0, 1):
        for sh in SHAPES:
            fs = lean_features(sh, h)
            f = lambda x: "⟨%s, %s⟩" % (ints(x[0]), nest(x[1], lambda t: "(%d, %s)" % (t[0], ints(t[1]))))
            s += "\n/-- The %d features of the shape with second part `%s`, %s marked letter. -/\n" % (len(fs), sh, "one" if h else "no")
            s += wrap("def feats%d_%s : List Feat := %s" % (h, sh, nest(fs, f))) + "\n"
    c = {sh: sum(SHAPES[sh]) for sh in SHAPES}
    for h in (0, 1):
        s += "\n/-- All features with %s marked letter are well formed. -/\ntheorem feats%d_wf :\n    " % ("one" if h else "no", h)
        s += " ∧\n    ".join("feats%d_%s.all (Feat.wf %d %d) = true" % (h, sh, h, c[sh]) for sh in SHAPES)
        s += " := by\n  decide +kernel\n"
    open(path, "w", encoding="utf-8", newline="\n").write(s + "\nend AutoMath.RechtReL7Core\n")

def tree_lit(items):
    if not items:
        return ".leaf"
    i = len(items) // 2
    k, p = items[i]
    return "(.node %d %s %s %s)" % (k, ints(p), tree_lit(items[:i]), tree_lit(items[i + 1:]))
def emit(dirname, out, dat, ns, chunk=50):
    """data and proofs for one certificate as Lean modules; returns the module names in dependency order"""
    os.makedirs(dirname, exist_ok=True)
    side, n0, m, files = out["side"], dat["n0"], out["m"], {}
    base = ns
    def new(title, imports, heavy=False):
        """modules with data or kernel checks import only Defs; the assembly module imports the whole core"""
        s = (HEAD if heavy else LIGHT).format(imp="@", ns=base + "." + side, title=title) + OPEN
        return s.replace("public import AutoMath.RechtReL7Core.@\n", "".join("public import %s\n" % i for i in imports))
    def put(name, s):
        open(os.path.join(dirname, side + name + ".lean"), "w", encoding="utf-8", newline="\n").write(s + "\nend %s.%s\n" % (base, side))
        files[name] = "%s.%s%s" % (base, side, name)
    s = new("The kernels, side %s" % side, ["AutoMath.RechtReL7Core.Defs"])
    for h in (0, 1):                                                 # subtrees of about 40 entries are separate definitions
        parts = []
        def tree(items):
            if len(items) > 40:
                i = len(items) // 2
                a, b = tree(items[:i]), tree(items[i + 1:])
                rhs = ".node %d %s %s %s" % (items[i][0], ints(items[i][1]), a, b)
            else:
                rhs = tree_lit(items)[1:-1]
            parts.append(rhs)
            return "t%d_%d" % (h, len(parts) - 1)
        tree(sorted(dat["trees"][h].items()))
        for q, rhs in enumerate(parts[:-1]):
            s += "\n/-- Part %d of the kernel with %d marked letters. -/\n" % (q, h) + wrap("noncomputable def t%d_%d : IntTree := %s" % (h, q, rhs)) + "\n"
        s += "\n/-- The kernel with %d marked letters. -/\n" % h + wrap("noncomputable def t%d : IntTree := %s" % (h, parts[-1])) + "\n"
    for nm, p in [("Q", dat["Q"]), ("R", dat["R"]), ("D0", dat["data"][0][0]), ("D1", dat["data"][1][0])]:
        s += "\n/-- Polynomial `%s`. -/\n" % nm + wrap("noncomputable def %s : ZPoly := %s" % (nm, ints(p))) + "\n"
    put("Kernel", s)
    mats = []
    for h in (0, 1):
        for F in dat["data"][h][1]:
            tag = "%d_%s" % (h, F["sh"])
            s = new("The matrix of the family `%s`, side %s" % (tag, side), ["AutoMath.RechtReL7Core.Defs"])
            for r, row in enumerate(F["M"]):
                s += "\n/-- Row %d. -/\n" % r + wrap("noncomputable def M%s_%d : List ZPoly := %s" % (tag, r, nest(row, ints))) + "\n"
            s += "\n/-- The matrix of the family `%s`. -/\n" % tag + wrap("noncomputable def M%s : PMat := [%s]" % (tag, ", ".join("M%s_%d" % (tag, r) for r in range(len(F["M"]))))) + "\n"
            put("M" + tag.replace("_", "S"), s)
            mats.append(files["M" + tag.replace("_", "S")])
    s = new("The families, side %s" % side, ["AutoMath.RechtReL7Core.Features"] + mats)
    for h in (0, 1):
        for F in dat["data"][h][1]:
            tag = "%d_%s" % (h, F["sh"])
            s += "\n/-- The family `%s`. -/\n" % tag + wrap("noncomputable def F%s : Fam := ⟨%d, feats%s, %s, M%s⟩" % (tag, F["c"], tag, ints(F["E"]), tag)) + "\n"
        s += "\n/-- All families with %d marked letters. -/\n" % h + wrap("noncomputable def fams%d : List Fam := [%s]" % (h, ", ".join("F%d_%s" % (h, sh) for sh in SHAPES))) + "\n"
    put("Data", s)
    asm, checks = "", []
    def check(name, title, imports, body):
        put(name, new(title, imports) + body)
        checks.append(files[name])
    # positivity: one theorem for each coefficient matrix, at most four large ones in a module
    for h in (0, 1):
        for F in dat["data"][h][1]:
            ex, tag, k = F["ex"], "%d_%s" % (h, F["sh"]), len(F["M"])
            sub, kk = ("(minorMat M%s)" % tag, k - 1) if F["y"] else ("M%s" % tag, k)
            tm = "(shiftMat 1 %s)" % sub if ex["mode"] == "split" else sub
            deg, thms = len(ex["T"]), []
            for r, T in enumerate(ex["T"]):
                thms.append(wrap("theorem sdd%s_%d : ∃ T, checkSDD %d (coefMat %d %s) T = true := ⟨%s, by decide +kernel⟩" % (tag, r, kk, r, tm, nest(T, ints))))
            if ex["mode"] == "split":
                thms.append(wrap("theorem sdd%s_pt : ∃ T, checkSDD %d (coefMat 0 %s) T = true := ⟨%s, by decide +kernel⟩" % (tag, kk, sub, nest(ex["T0"][0], ints))))
            thms.append("theorem deg%s : degLE %d %s = true := by decide +kernel" % (tag, deg, tm))
            if F["y"]:
                thms.append("/-- A vector in the kernel of the matrix. -/\n" + wrap("noncomputable def y%s : List ZPoly := %s" % (tag, nest(F["y"], ints))) + "\n\ntheorem ker%s : kerCheck %d M%s y%s = true := by decide +kernel" % (tag, k, tag, tag))
            per = 4 if kk > 20 else len(thms)
            for q in range(0, len(thms), per):
                name = "Sdd%s%s" % (tag.replace("_", "S"), "" if per == len(thms) else "P%d" % (q // per))
                check(name, "Diagonal dominance for the family `%s`" % tag, [files["M" + tag.replace("_", "S")]], "\n" + "\n\n".join(thms[q:q + per]) + "\n")
            s = "\ntheorem all%s : ∀ r < %d, ∃ T, checkSDD %d (coefMat r %s) T = true := by\n  intro r hr\n  interval_cases r\n" % (tag, deg, kk, tm)
            s += "".join("  · exact sdd%s_%d\n" % (tag, r) for r in range(deg))
            s += "\ntheorem form%s (n : ℕ) (hn : %d ≤ n) :\n    PosForm %d (pval %s ((n : ℝ) - %d)) := by\n" % (tag, n0, kk, sub, n0)
            if ex["mode"] == "split":
                s += "  rcases hn.eq_or_lt with rfl | h1\n  · rw [show ((%d : ℕ) : ℝ) - %d = 0 by norm_num]\n    exact PosForm.of_point sdd%s_pt\n" % (n0, n0, tag)
                s += "  · have h2 : (%d : ℝ) + 1 ≤ n := by exact_mod_cast h1\n    refine PosForm.of_shift 1 (PosForm.of_sdd deg%s all%s ?_)\n    push_cast\n    linarith\n" % (n0, tag, tag)
            else:
                s += "  have h : (%d : ℝ) ≤ n := by exact_mod_cast hn\n  exact PosForm.of_sdd deg%s all%s (by linarith)\n" % (n0, tag, tag)
            s += "\ntheorem pos%s (n : ℕ) (hn : %d ≤ n) : F%s.Pos ((n : ℝ) - (%d : ℕ)) := by\n" % (tag, n0, tag, n0)
            if F["y"]:
                s += "  have h : (%d : ℝ) ≤ n := by exact_mod_cast hn\n  exact PosForm.of_kernel ker%s (by push_cast; linarith) (form%s n hn)\n" % (n0, tag, tag)
            else:
                s += "  exact form%s n hn\n" % tag
            asm += s
    D = [files["Kernel"], files["Data"]]
    # frame identity in chunks; the long lists of the pairs (3, 3) are separate modules
    for h in (0, 1):
        small, cases = "", {}
        for i in range(L + 1):
            for j in range(L + 1):
                N = len(rgs_from(i + j, h))
                cs = cases[i, j] = -(-N // chunk)
                for c in range(cs):
                    t = "\ntheorem star%d_%d%d_%d :\n    starAll t%d D%d fams%d %d %d %d (((rgsFrom %d %d).drop (%d * %d)).take %d) = true := by\n  decide +kernel\n" % (h, i, j, c, h, h, h, n0, h, i, i + j, h, c, chunk, chunk)
                    if cs > 1:
                        check("Star%dS%d%dP%d" % (h, i, j, c), "The frame identity with %d marked letters, lengths %d and %d, part %d" % (h, i, j, c), D, t)
                    else:
                        small += t
        check("Star%d" % h, "The frame identity with %d marked letters, short words" % h, D, small)
        asm += "\ntheorem star%d : StarOk t%d D%d fams%d %d %d %d := by\n  intro i hi j hj\n  interval_cases i <;> interval_cases j\n" % (h, h, h, h, n0, h, L)
        for (i, j), cs in cases.items():
            asm += "  · refine all_of_chunks _ _ %d %d (by decide +kernel) fun c hc => ?_\n    interval_cases c\n" % (chunk, cs)
            asm += "".join("    · exact star%d_%d%d_%d\n" % (h, i, j, c) for c in range(cs))
    s, ls, wchunk = "", {}, 300
    for l in range(2 * L + 2):
        cs = ls[l] = -(-len(rgs_from(l, 0)) // wchunk)
        for c in range(cs):
            s += "\ntheorem words%d_%d :\n    wordsAll t0 t1 %d %d Q R (((allRGS %d).drop (%d * %d)).take %d) = true := by\n  decide +kernel\n" % (l, c, L, m, l, c, wchunk, wchunk)
    check("Words", "The word identity", [files["Kernel"]], s)
    asm += "\ntheorem words : WordsOk t0 t1 %d %d Q R := by\n  intro l hl\n  interval_cases l\n" % (L, m)
    for l, cs in ls.items():
        asm += "  · refine all_of_chunks _ _ %d %d (by decide +kernel) fun c hc => ?_\n    interval_cases c\n" % (wchunk, cs)
        asm += "".join("    · exact words%d_%d\n" % (l, c) for c in range(cs))
    s = new("The certificate, side %s" % side, ["AutoMath.RechtReL7Core.Certificate"] + checks, heavy=True) + asm
    s += "\ntheorem cert : SideCert %d %d %d %s t0 t1 Q R D0 D1 fams0 fams1 where\n  words := words\n  star₀ := star0\n  star₁ := star1\n" % (m, n0, L, "1" if out["sigma"] > 0 else "(-1)")
    for f in ("posQ", "posD₀", "posD₁", "ratio", "fams₀", "fams₁"):
        s += "  %s := by decide +kernel\n" % f
    for h, sub in ((0, "₀"), (1, "₁")):
        s += "  pos%s := by\n    simp only [fams%d, List.forall_mem_cons]\n    exact ⟨%s, by simp⟩\n" % (sub, h, ", ".join("pos%d_%s" % (h, sh) for sh in SHAPES))
    put("Cert", s)
    return files

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--m", type=int, nargs="+", default=[6, 7])
    ap.add_argument("--n0", choices=["theorem", "native"], default="theorem")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--out")
    ap.add_argument("--emit")
    ap.add_argument("--root", default="AutoMath", help="first component of the emitted module names")
    ap.add_argument("--features")
    a = ap.parse_args()
    if a.features:
        features_file(a.features)
    jobs = [("%s%d" % (sd, m), THEOREM_N0[m] if a.n0 == "theorem" else None) for m in a.m for sd in "LU"]
    res, ok = [], True
    with ProcessPoolExecutor(a.jobs) as ex:
        for out, dat in ex.map(task, jobs):
            bad = [k for k, v in out["checks"].items() if not v]
            print(out["cert"], "n0 = %d" % out["n0"], "OK" if out["ok"] else "FAIL %s" % bad, {k: out.get(k) for k in ("word_patterns", "orbits_K0", "orbits_K1", "coefficient_matrices", "max_C_bits", "max_T_bits", "K_bits", "seconds")}, flush=True)
            for nm, s in out.get("blocks", {}).items():
                print("   ", nm, s, flush=True)
            ok &= out["ok"]
            res.append(out)
            if a.emit and out["ok"]:
                f = emit(os.path.join(a.emit, "RechtRe%d" % out["m"]), out, dat, "%s.RechtRe%d" % (a.root, out["m"]))
                print("    wrote", len(f), "modules", flush=True)
    if a.out:
        json.dump({"n0_mode": a.n0, "results": res, "ok": ok}, open(a.out, "w"), indent=1)
    print("RESULT", "PASS" if ok else "FAIL")
    sys.exit(0 if ok else 1)
if __name__ == "__main__":
    main()
