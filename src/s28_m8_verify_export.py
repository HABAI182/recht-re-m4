"""Independent checker for the Step 28 export.  Standard library only; imports nothing from this project, and shares no code with
s28_m8_int_sdd_export.py.  Every test is an exact integer or Fraction computation.

  A  kernel      exported integer polynomials / Q  =  the original certificate, as rational functions, on all 1795 stored orbits and transposes
  B  words       all 26443 patterns of length <= 9: coefficient Q (empty word), R (8 different letters), 0 (else); R (n)_8 = sigma Q n^8
  C  frames      D P(u,v) = sum F X g on all 6815 (h = 0) and 33210 (h = 1) patterns of pairs of words of length <= 4
  D  tables      X = sum E M W, with W recomputed from the group elements; slots and permutations valid
  E  SDD         every coefficient matrix C is symmetric, T lower triangular with positive diagonal, T^t C T diagonally dominant; the pieces
                 (points and tail) cover all n >= n0; kernel vector of the singular block; D, Q > 0 and E, F >= 0 for s >= 0
  F  witnesses   all nine: integer matrices c A_j rebuilt from (beta, kappa, e), symmetric, PSD (exact LDL^t), sum = n c I, value and strict margin,
                 chain vectors, one value for several orders of the letters
  G  controls    tampered data must be rejected by B, C, D, E and F
Usage: python s28_m8_verify_export.py [--jobs 4]   exit code 0 iff everything passes."""
import argparse, json, os, sys, time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations
WS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "workspace")
load = lambda f: json.load(open(os.path.join(WS, f), encoding="utf8"))

def ev(p, x):
    r = 0
    for a in reversed(p):
        r = r * x + a
    return r
def add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]
def mul(p, q):
    r = [0] * max(0, len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r if p and q else []
def same(p, q):
    n = max(len(p), len(q))
    return all((p[i] if i < len(p) else 0) == (q[i] if i < len(q) else 0) for i in range(n))
def falling(a, k):
    """(s+a)(s+a-1)... k factors"""
    r = [1]
    for i in range(k):
        r = mul(r, [a - i, 1])
    return r
def labels(w, start):
    d = {x: x for x in range(start)}
    return tuple(d.setdefault(x, len(d)) for x in w)
def strings(length, k):
    out = [((), k)]
    for _ in range(length):
        out = [(w + (x,), max(m, x + 1)) for w, m in out for x in range(m + 1)]
    return [w for w, _ in out]

def kernel_dict(rows):
    d = {(tuple(u), tuple(v)): p for u, v, p in rows}
    assert len(d) == len(rows)
    return d
def part_A(side):
    ex, src = load("s28_m8_int_%s.json" % side), load("m8_p0_uniform_cert_%s.json" % side)
    K = [kernel_dict(ex["h"][h]["kernel"]) for h in (0, 1)]
    n0, bad, seen = ex["n0"], 0, set()
    # num(1/n) Q(n) = P(n) prod (1-j/n)^e_j, times n^(deg num + sum e), is an identity of polynomials in n; count points beyond its degree
    need = max(len(k["num"]) for k in src["kernel"]) + sum(src["e"]) + len(ex["Q"]) + max(len(p) for d in K for p in d.values())
    pts = range(n0, n0 + need)
    dens = {n: 1 for n in pts}
    for n in pts:
        for j, e in enumerate(src["e"]):
            dens[n] *= Fraction(n - j, n) ** e
    for k in src["kernel"]:
        h = 0 if k["X"] == "A0" else 1
        num = [Fraction(a) for a in k["num"]]
        for u, v in ((k["u"], k["v"]), (k["v"], k["u"])):
            u, v = [0 if x == "k" else x + h for x in u], [0 if x == "k" else x + h for x in v]
            w = labels(u + v, h)
            key = (w[:len(u)], w[len(u):])
            p = K[h].get(key)
            seen.add((h, key))
            if p is None:
                bad += 1
                continue
            bad += not all(ev(num, Fraction(1, n)) * ev(ex["Q"], n - n0) == ev(p, n - n0) * dens[n] for n in pts)
    tot = len(K[0]) + len(K[1])
    ok = bad == 0 and len(seen) == tot
    return [("A %s kernel equals the certificate (%d stored orbits, %d ordered, %d points, %d mismatches)" % (side, len(src["kernel"]), tot, need, bad), ok and tot == 499 + 2885)]

def word_errors(K, Q, R, m, L=4):
    cnt = bad = 0
    for l in range(2 * L + 2):
        for w in strings(l, 0):
            cnt += 1
            t = []
            for i in range(l + 1):
                u, v = w[:i][::-1], w[i:]
                if len(u) <= L and len(v) <= L:
                    z = labels(u + v, 0)
                    t = add(t, K[0].get((z[:i], z[i:]), []))
                if v and len(u) <= L and len(v) <= L + 1:                    # middle letter v[0]: + K1 - K0
                    x, v1 = v[0], v[1:]
                    z = labels(u + v1, 0)
                    t = add(t, [-a for a in K[0].get((z[:i], z[i:]), [])])
                    d = {x: 0}
                    z = tuple(d.setdefault(y, len(d)) for y in u + v1)
                    t = add(t, K[1].get((z[:i], z[i:]), []))
            bad += not same(t, Q if l == 0 else R if (l == m and len(set(w)) == m) else [])
    return cnt, bad
def part_B(side):
    ex = load("s28_m8_int_%s.json" % side)
    K, n0, m = [kernel_dict(ex["h"][h]["kernel"]) for h in (0, 1)], ex["n0"], ex["m"]
    pw = [1]
    for _ in range(m):
        pw = mul(pw, [n0, 1])
    out = [("B %s ratio R (n)_8 = sigma Q n^8, sigma = %d" % (side, ex["sigma"]), ex["sigma"] == {"L": 1, "U": -1}[side] and n0 == {"L": 14, "U": 11}[side] and
            same(mul(ex["R"], falling(n0, m)), [ex["sigma"] * a for a in mul(ex["Q"], pw)]))]
    cnt, bad = word_errors(K, ex["Q"], ex["R"], m)
    out.append(("B %s word identity, %d patterns, %d errors" % (side, cnt, bad), cnt == 26443 and bad == 0))
    return out
def control_B(side):
    ex = load("s28_m8_int_%s.json" % side)
    K = [kernel_dict(ex["h"][h]["kernel"]) for h in (0, 1)]
    key = ((), (0,))
    K[0][key] = [K[0][key][0] + 1] + K[0][key][1:]
    small = lambda R: word_errors(K, ex["Q"], R, 8, 4)[1]
    return [("G %s word identity rejects a changed kernel entry" % side, small(ex["R"]) > 0)]

def star_errors(H, n0, h, i_range, only=None):
    K, N0 = kernel_dict(H["kernel"]), n0 - h                                # N = s + N0 letters outside the mark
    G = {(c, q): [(-1) ** q * 2 ** c * a for a in falling(N0 - c - q, c - q)] for c in range(5) for q in range(c + 1)}
    index = []
    for lv in H["levels"]:
        d = {}
        for i, (p, S) in enumerate(lv["slots"]):
            d.setdefault(tuple(p), []).append((i, S))
        index.append(d)
    cnt = bad = 0
    for i in i_range:
        for j in range(5):
            for w in strings_after(i + j, h):
                u, v = w[:i], w[i:]
                if only is not None and (u, v) not in only:
                    continue
                cnt += 1
                pu, pv, tot = labels(u, h), labels(v, h), []
                for lv, d in zip(H["levels"], index):
                    A, B = d.get(pu, []), d.get(pv, [])
                    if not A or not B:
                        continue
                    c, acc = lv["c"], {}
                    for a, S in A:
                        X = [u[z] for z in S]
                        for b, T in B:
                            Y, cell = [v[z] for z in T], lv["X"][a][b]
                            for tau, x in zip(lv["perms"], cell):
                                Yt = [Y[z] for z in tau]
                                eq = sum(x1 == y1 for x1, y1 in zip(X, Yt))
                                if len(set(X) & set(Yt)) == eq:            # no letter occurs at two different places
                                    acc[c - eq] = add(acc.get(c - eq, []), x)
                    part = []
                    for q, x in acc.items():
                        part = add(part, mul(G[c, q], x))
                    tot = add(tot, mul(lv["F"], part))
                bad += not same(mul(H["D"], K.get((u, v), [])), tot)
    return cnt, bad
def strings_after(length, h):
    out = [((), h)]
    for _ in range(length):
        out = [(w + (x,), max(m, x + 1)) for w, m in out for x in range(m + 1)]
    return [w for w, _ in out]
def part_C(arg):
    side, h, i = arg
    ex = load("s28_m8_int_%s.json" % side)
    return ("C", side, h) + star_errors(ex["h"][h], ex["n0"], h, [i])
def control_C(side):
    ex = load("s28_m8_int_%s.json" % side)
    H = ex["h"][1]
    H["levels"][2]["X"][0][0][0][0] += 1
    p = tuple(H["levels"][2]["slots"][0][0])
    return [("G %s frame identity rejects a changed table entry" % side, star_errors(H, ex["n0"], 1, [len(p)], {(p, p)})[1] > 0)]

def part_D(side):
    ex, out = load("s28_m8_int_%s.json" % side), []
    mult = {0: [5, 10, 10, 10, 5, 10, 5, 1, 3, 2, 3, 1], 1: [15, 30, 25, 25, 9, 18, 9, 1, 3, 2, 3, 1]}
    for h in (0, 1):
        ok, sizes, tested, ctl = True, [], 0, False
        for c, lv in enumerate(ex["h"][h]["levels"]):
            ps, sl = [tuple(p) for p in lv["perms"]], lv["slots"]
            ok &= lv["c"] == c and len(set(ps)) == len(ps) and all(sorted(p) == list(range(c)) for p in ps)
            ok &= len({(tuple(p), tuple(S)) for p, S in sl}) == len(sl)
            for p, S in sl:
                L = [p[z] for z in S]
                ok &= len(S) == c == len(set(L)) and all(x >= h for x in L) and len(set(p)) == len(p) <= 4 and labels(p, h) == tuple(p)
            for S in lv["shapes"]:
                sizes.append(len(S["M"]))
                ok &= S["f"] == len(S["gens"]) and len(S["M"]) == S["f"] * len(sl)
                for a, ga in enumerate(S["gens"]):
                    for b, gb in enumerate(S["gens"]):
                        w = dict.fromkeys(ps, 0)
                        for x, s in ga:
                            for y, r in gb:
                                tau = [0] * c
                                for z in range(c):
                                    tau[s[z]] = r[z]
                                w[tuple(tau)] += x * y
                        ok &= [w[p] for p in ps] == S["W"][a][b]
            for i in range(len(sl)):
                for j in range(len(sl)):
                    for k in range(len(ps)):
                        t = []
                        for S in lv["shapes"]:
                            f, z = S["f"], []
                            for a in range(f):
                                for b in range(f):
                                    co = S["W"][a][b][k]
                                    if co:
                                        z = add(z, [co * e for e in S["M"][i * f + a][j * f + b]])
                            t = add(t, mul(z, S["E"]))
                        ok &= same(t, lv["X"][i][j][k])
                        tested += 1
                        if tested == 1:
                            ctl = not same(add(t, [1]), lv["X"][i][j][k])
        out.append(("D %s h=%d tables = sum E M W on %d entries, sizes %s" % (side, h, tested, sizes), ok and sizes == mult[h] and ctl))
    return out

def shift(p, a):
    r = []
    for c in reversed(p):
        r = add(mul(r, [a, 1]), [c])
    return r
def dominant(C, T):
    n = len(C)
    if len(T) != n or any(len(r) != n for r in C) or any(C[i][j] != C[j][i] for i in range(n) for j in range(i)):
        return False
    if any(T[i][i] <= 0 or any(T[i][i + 1:]) for i in range(n)):
        return False
    col = [[(k, T[k][j]) for k in range(n) if T[k][j]] for j in range(n)]
    CT = [[sum(r[k] * t for k, t in cj) for cj in col] for r in C]
    B = [[sum(t * CT[k][j] for k, t in ci) for j in range(n)] for ci in col]
    return all(sum(map(abs, B[i])) <= 2 * B[i][i] for i in range(n))
def part_E(arg):
    side, h = arg
    ex, out = load("s28_m8_int_%s.json" % side), []
    H, ok, nm, big, bc, bt, rej = ex["h"][h], True, 0, 0, 0, 0, True
    nonneg = lambda p: all(a >= 0 for a in p)
    ok &= H["D"][0] > 0 and nonneg(H["D"]) and ex["Q"][0] > 0 and nonneg(ex["Q"])
    for lv in H["levels"]:
        ok &= nonneg(lv["F"]) and h + 2 * lv["c"] <= ex["n0"]
        for S in lv["shapes"]:
            ok &= nonneg(S["E"])
            M, y = S["M"], S["y"]
            if y is not None:
                k = len(M)
                ok &= len(y) == k and y[0][0] > 0 and nonneg(y[0]) and all(same(M[i][j], M[j][i]) for i in range(k) for j in range(i))
                for r in M:
                    t = []
                    for p, z in zip(r, y):
                        t = add(t, mul(p, z))
                    ok &= not any(t)
                M = [r[1:] for r in M[1:]]
            kinds = [(p["kind"], p["shift"]) for p in S["pieces"]]
            ok &= kinds == [("point", i) for i in range(len(kinds) - 1)] + [("tail", len(kinds) - 1)]
            for p in S["pieces"]:
                Z = [[shift(q, p["shift"]) for q in r] for r in M]
                D = 1 if p["kind"] == "point" else max([max([i + 1 for i, a in enumerate(q) if a], default=0) for r in Z for q in r])
                Cs = [[[q[d] if d < len(q) else 0 for q in r] for r in Z] for d in range(D)]
                ok &= len(p["T"]) == D
                for C, T in zip(Cs, p["T"]):
                    ok &= dominant(C, T)
                    nm, big = nm + 1, max(big, len(C))
                    bc, bt = max(bc, max(abs(x).bit_length() for r in C for x in r)), max(bt, max(abs(x).bit_length() for r in T for x in r))
                    C[0][0] = -C[0][0]
                    rej &= not dominant(C, T)
    return [("E %s h=%d: %d coefficient matrices diagonally dominant, max size %d, C <= %d bits, T <= %d bits" % (side, h, nm, big, bc, bt), ok),
            ("G %s h=%d: all altered matrices rejected" % (side, h), rej)]

def part_F(idx):
    src = load("m8_rational_witnesses.json")
    kind, w = ([("lower", x) for x in src["lower"]] + [("upper", x) for x in src["upper"]])[idx]
    g = load("s28_m8_int_witnesses.json")[idx]
    n, c, be, ka, ep = w["n"], g["c"], Fraction(w["beta"]), Fraction(w["kappa"]), Fraction(w["e"])
    prs = list(combinations(range(n), 2)) if kind == "upper" else []
    d = n + len(prs)
    ok = g["kind"] == kind and g["n"] == n and g["d"] == d == w["d"]
    A = []
    for j in range(n):
        z = [Fraction(int(i == j)) - Fraction(1, n) for i in range(n)]
        M = [[Fraction(int(a == b)) for b in range(d)] for a in range(d)]
        for a in range(n):
            for b in range(n):
                M[a][b] += -be * ((a == b) - Fraction(1, n)) + be * n * z[a] * z[b] + ka * (z[a] + z[b])
        for x, pr in enumerate(prs):
            for l in range(n):
                if l != j:
                    v = ep * (int(set(pr) == {j, l}) - Fraction((j in pr) + (l in pr), n - 2) + Fraction(2, (n - 1) * (n - 2)))
                    M[n + x][l] += v
                    M[l][n + x] += v
        ok &= all((c * e).denominator == 1 for r in M for e in r)
        A.append([[int(c * e) for e in r] for r in M])
    def entry(j, a, b):                                                    # the integer data that the Lean files use
        if a < n and b < n:
            return (g["p"] if a == j else g["q"]) if a == b else g["r"] if j in (a, b) else g["s"]
        if a >= n and b >= n:
            return c * (a == b)
        if a < n:
            a, b = b, a
        pr = prs[a - n]
        return 0 if b == j else g["w"][2] if set(pr) == {j, b} else g["w"][1] if j in pr or b in pr else g["w"][0]
    ok &= all(A[j][a][b] == entry(j, a, b) == A[j][b][a] for j in range(n) for a in range(d) for b in range(d))
    ok &= all(sum(A[j][a][b] for j in range(n)) == n * c * (a == b) for a in range(d) for b in range(d))
    def psd(M):                                                            # fraction-free elimination; zero pivots need zero columns
        M, prev = [list(r) for r in M], 1
        for k in range(len(M)):
            p = M[k][k]
            if p < 0 or (p == 0 and any(M[i][k] for i in range(k + 1, len(M)))):
                return False
            if p == 0:
                continue
            for i in range(k + 1, len(M)):
                f = M[i][k]
                for q in range(k + 1, len(M)):
                    M[i][q] = (M[i][q] * p - f * M[k][q])
                    if prev != 1:
                        assert M[i][q] % prev == 0
                        M[i][q] //= prev
            prev = p
        return True
    ok &= all(psd(M) for M in A[:2] + A[-1:])                               # the others are simultaneous permutations of these
    neg = [list(r) for r in A[0]]
    neg[1][1] -= 3 * c * n
    ctl = not psd(neg)
    u = [1] * n + [0] * len(prs)
    def word(order):
        vec, ch = u, [u]
        for j in reversed(order):
            vec = [sum(x * y for x, y in zip(r, vec) if y) for r in A[j]]
            ch.append(vec)
        return sum(vec[:n]), ch[::-1]
    tot, ch = word(range(8))
    for o in (range(7, -1, -1), [3, 0, 5, 7, 1, 6, 2, 4], [(5 * i + n - 1) % n if n in (8, 9, 11, 12, 13) else (3 * i + 1) % n for i in range(8)]):
        assert len(set(o)) == 8
        ok &= word(list(o))[0] == tot
    val, bound = Fraction(w["value"]), n * c ** 8
    margin = -tot - bound if kind == "lower" else tot - bound
    ok &= Fraction(tot, bound) == val and margin > 0 and g["total"] == tot and g["bound"] == bound and g["margin"] == margin
    if kind == "lower":
        ok &= g["chain"] == ch
    else:
        ok &= all(x[0] == v[:n] and all(x[1][a][b] == (0 if a == b else v[n + prs.index((min(a, b), max(a, b)))]) for a in range(n) for b in range(n)) for x, v in zip(g["chain"], ch))
        P, Q, R, S = g["schur"]
        B = A[0]
        for a in range(n):
            for b in range(n):
                z = c * B[a][b] - sum(B[x][a] * B[x][b] for x in range(n, d))
                ok &= z == ((P if a == 0 else Q) if a == b else R if 0 in (a, b) else S)
    P, Q, R, S = g["schur"] if kind == "upper" else (g[x] for x in "pqrs")
    ok &= P > 0 and S <= Q and (n - 1) * R * R <= P * (Q - S + (n - 1) * S)
    return [("F %s n=%d d=%d c=%d: integer, symmetric, PSD, sum n c I, value %s %.6f" % (kind, n, d, c, "< -1:" if kind == "lower" else "> 1:", float(val)), ok), ("G %s n=%d: altered matrix rejected" % (kind, n), ctl)]

def run(job):
    f, a = job
    t = time.time()
    r = globals()[f](a)
    return r, time.time() - t
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    t0 = time.time()
    jobs = [("part_C", (s, 1, i)) for i in (4, 3) for s in "UL"] + [("part_B", s) for s in "UL"] + [("part_F", i) for i in range(8, -1, -1)] + [("control_B", s) for s in "UL"]
    jobs += [("part_E", (s, h)) for h in (1, 0) for s in "UL"] + [("part_C", (s, h, i)) for s in "UL" for h in (0, 1) for i in range(5) if not (h and i > 2)]
    jobs += [("part_A", s) for s in "UL"] + [("part_D", s) for s in "UL"] + [("control_C", s) for s in "UL"]
    res, star, ok = [], {}, True
    with ProcessPoolExecutor(a.jobs) as ex:
        for r, dt in ex.map(run, jobs):
            if isinstance(r, tuple):
                k = r[1:3]
                star[k] = [star.get(k, [0, 0])[0] + r[3], star.get(k, [0, 0])[1] + r[4]]
            else:
                res += r
    for (s, h), (cnt, bad) in star.items():
        res.append(("C %s h=%d frame identity, %d patterns, %d errors" % (s, h, cnt, bad), bad == 0 and cnt == (33210 if h else 6815)))
    for name, good in sorted(res):
        print("PASS" if good else "FAIL", name, flush=True)
        ok &= good
    json.dump({"checks": [{"check": n, "ok": bool(g)} for n, g in sorted(res)], "total": len(res), "passed": sum(bool(g) for _, g in res), "ok": bool(ok), "seconds": round(time.time() - t0, 1)},
              open(os.path.join(WS, "s28_m8_verify.json"), "w"), indent=1)
    print("%d/%d checks pass, %.1f s" % (sum(bool(g) for _, g in res), len(res), time.time() - t0), flush=True)
    return 0 if ok else 1
if __name__ == "__main__":
    sys.exit(main())
