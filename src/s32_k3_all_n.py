"""k = 3 fails for every n >= 12888.   mode 'gen': produce workspace/s32_k3_all_n.json (float search);  mode 'check' (default): exact verification, standard library only.
Data P=2m a^4/n, Q=2m a^2b^2/n, R=2m b^4/n (Q^2=PR), S=g^2 N/n, X=x^2 fixed on a segment of n; p=2m/n. Then with v=Q S X(1+X):
F = (P+Q) + (P+Q)(P+R)(3n-2)/(n-2) - (n/(n-2))(P+Q)(P+2Q+R)/p + v (3n-2)/(n-2) - 4 - 2 sqrt(P p) n/(n-2),
and Phi^3(I) on V depends only on P,Q,R,S,X,N and is decreasing in N.  F>0 and Phi^3(I)<1 on V give failure for small eps."""
import sys, os, json, math
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "..", "workspace", "s32_k3_all_n.json")
def below1(P, Q_, R, S, X, N):
    """largest eigenvalue of Phi^3(I)|V < 1, exact"""
    T = [[P, Q_], [Q_, R]]; chi = [Fr(1), Fr(1)]; om = 1 + X
    for _ in range(3):
        t = [T[0][0] * chi[0] + T[0][1] * chi[1], T[1][0] * chi[0] + T[1][1] * chi[1]]; w = S * om; chi = [t[0], t[1] + w * X]; om = X * t[1] + w * (X * X + (2 * X + 1) / N)
    a, b = 1 - t[1] - w * X, 1 - w / N; return t[0] < 1 and a > 0 and b > 0 and a * b > w * w * X / N
def usqrt(v):                                          # rational upper bound of sqrt(v)
    return Fr(math.isqrt(int(v * 10 ** 40)) + 1, 10 ** 20)
def Fval(P, Q_, R, S, X, n, p, root=None):
    v = Q_ * S * X * (1 + X); s = usqrt(P * p) if root is None else root
    return (P + Q_) + (P + Q_) * (P + R) * Fr(3 * n - 2, n - 2) - Fr(n, n - 2) * (P + Q_) * (P + 2 * Q_ + R) / p + v * Fr(3 * n - 2, n - 2) - 4 - 2 * s * Fr(n, n - 2)
def seg_data(s): P, rho, S, X, p = (Fr(s[c]) for c in ("P", "rho", "S", "X", "p")); return P, P * rho, P * rho * rho, S, X, p
def ok(s, n):
    P, Q_, R, S, X, p = seg_data(s); m = round(p * n / 2); N = n - 2 - 2 * m
    return N > 0 and below1(P, Q_, R, S, X, N) and Fval(P, Q_, R, S, X, n, Fr(2 * m, n)) > 0
def uniform(s, n1):
    """all n >= n1 with N = N1 := n1-2-2 floor(p n1/2) jumps, m = floor(p n/2), the rest idle: every term bounded by its worst value"""
    P, Q_, R, S, X, p = seg_data(s); N = n1 - 2 - 2 * int(p * n1 / 2); lo = p - Fr(2, n1); v = Q_ * S * X * (1 + X); c = Fr(n1, n1 - 2)
    f = (P + Q_) + 3 * (P + Q_) * (P + R) - c * (P + Q_) * (P + 2 * Q_ + R) / lo + 3 * v - 4 - 2 * usqrt(P * p) * c
    return f > 0 and N > 0 and below1(P, Q_, R, S, X, N), N, f
def gen():
    os.environ["HOP"] = "h"; sys.argv = ["x", "3", "13000", "0"]; import types; src = open(os.path.join(HERE, "s32_find_witness.py")).read().split("a2=[")[0]; G = {}; exec(src, G); import numpy as np, torch
    v = np.array([.5 * math.log(.887), .5 * math.log(.519), math.log(.386 / .614), .5 * math.log(.0103), math.log(824)]); segs = []; n = 12888; sol = None
    while True:
        f, v = G["sol"](v, float(n)); o = G["model"](G["full"](torch.tensor(v)), 3, float(n), True); B, p, x2, S = o[1][0, 0], o[2][0], o[3].item(), o[4].item(); p0 = 2 * round(p[0].item() * (n - 2) / 2) / n
        mk = lambda c: dict(P=str(Fr(p[0].item() * B[0, 0].item() ** 2 * c).limit_denominator(10 ** 10)), rho=str(Fr(B[1, 1].item() / B[0, 0].item()).limit_denominator(10 ** 10)), S=str(Fr(S * c).limit_denominator(10 ** 7)), X=str(Fr(x2).limit_denominator(10 ** 13)), p=str(Fr(p0).limit_denominator(10 ** 10)), n0=n)
        cand = [mk(1 - 10 ** -e) for e in (8, 7, 6, 5.5, 5, 4.75, 4.5, 4.25, 4, 3.75, 3.5, 3)]; s = cand[0]
        for t in ([y for y in cand if uniform(y, n)[0]], [y for y in cand if ok(y, n) and ok(y, n + 20)], [y for y in cand if ok(y, n)]):
            if t: s = t[0]; break
        if uniform(s, n)[0]: s["n1"] = None; segs.append(s); break
        assert ok(s, n), (n, f, below1(*seg_data(s)[:5], n - 2 - 2 * round(seg_data(s)[5] * n / 2)), float(Fval(*seg_data(s)[:5], n, seg_data(s)[5]))); e = n
        while e < n + 400 and ok(s, e + 1): e += 1
        s["n1"] = e; segs.append(s); n = e + 1
    json.dump(segs, open(OUT, "w"), indent=0); print("segments", [(s["n0"], s["n1"]) for s in segs])
def check():
    segs = json.load(open(OUT)); nxt = 12888; Nmax = 0
    import s32_weakvar_k_verify as V; w = V.load(os.path.join(HERE, "..", "workspace", "s32_witness_k3.json")); n, m, N, a, b, g, x = V.size(w), w["m"][0], w["N"], w["a"][0], w["b"][0], w["g"], w["x"]; z = (0,) * 3; u0 = ([Fr(1), Fr(0)], Fr(0)); s0 = []; m0 = []
    for r in range(3):
        acc = [Fr(0), Fr(0)]
        def h(u, pr, us, lf): acc[0] += pr * (u[0][0] ** 2 + u[0][1] ** 2 + u[1] ** 2); acc[1] += pr * u[0][0]
        V.words(w, u0, r, z, h); s0.append(acc[0]); m0.append(acc[1])
    p = Fr(2 * m, n); P, Q_, R, S, X = p * a ** 4, p * a * a * b * b, p * b ** 4, g * g * N / n, x * x; s1 = P + Q_; s2 = s1 * (P + R) + Q_ * S * X * (1 + X)
    direct = -4 * m0[0] - 2 * m0[1] + (n - 2) * s0[1] - (n - 1) * s1 + (n - 3) * s0[2] - (n - 1) * s2
    assert direct == Fval(P, Q_, R, S, X, n, p, root=p * a * a); print("closed form of F = word enumeration (exact, witness n=%d)" % n)
    for s in segs:
        assert s["n0"] == nxt
        if s["n1"] is None:
            good, N1, f = uniform(s, nxt); assert good; Nmax = max(Nmax, N1); print("all n >= %d: F >= %.5f with N = %d jumps" % (nxt, float(f), N1)); break
        for n in range(s["n0"], s["n1"] + 1): assert ok(s, n), n; Nmax = max(Nmax, n - 2 - 2 * round(Fr(s["p"]) * n / 2))
        nxt = s["n1"] + 1
    else: raise AssertionError("no uniform segment")
    assert not ok(segs[0], 12700) and not uniform(segs[-1], 12700)[0]; print("negative controls rejected; k=3 fails for every n >= 12888 and every d >= %d.  ALL PASS" % (3 + Nmax))
if __name__ == "__main__": sys.path.insert(0, HERE); gen() if sys.argv[1:] == ["gen"] else check()
