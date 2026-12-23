"""Exact check of counterexamples to the second Recht-Re inequality ||E_wo|| <= ||E_wr|| for products of length k.
Standard library only; every comparison is made in fractions.Fraction.   usage: verify.py [file.json ...]   (default: workspace/s32_witness_k*.json)

Matrices on R phi + span(v_0..v_{K-1}) + R^N, K = k-1, dimension d = k+N, all real symmetric PSD:
  2       probes  (phi + eps v_0)(..)^T, (phi - eps v_0)(..)^T
  m_l x 2 hops    phi phi^T + w w^T, w = a_l v_{l-1} +- b_l v_l        (l = 1..K-1, both signs, m_l copies of each)
  N       jumps   phi phi^T + g (x v_{K-1} + e_r)(x v_{K-1} + e_r)^T    (r = 1..N, g = beta > 0)
  z       idle    phi phi^T
n = 2 + 2 sum m_l + N + z.
E_wr is exactly diagonal up to one 2x2 block, so ||E_wr|| is decided exactly.  ||E_wo|| >= <phi,E_wo phi>, computed exactly by enumerating letter types."""
import sys, os, json, glob, itertools
from fractions import Fraction as Q

def size(w): return 2 + 2 * sum(w["m"]) + w["N"] + w["z"]

def e_wr(w):
    """entries of Phi^k(I): r (phi phi), t (chain diagonal), c = coefficient of M0 = (1/N) sum_r (x v+e_r)(x v+e_r)^T"""
    k, m, N, a, b, x, g, e2 = w["k"], w["m"], w["N"], w["a"], w["b"], w["x"], w["g"], w["eps"] ** 2
    K, n = k - 1, size(w); r, t, c = Q(1), [Q(1)] * K, Q(0); first = True
    for _ in range(k):
        chi = t[:]
        if not first: chi[K - 1] += c * x * x
        om = 1 + x * x if first else x * x * t[K - 1] + c * (x ** 4 + (2 * x * x + 1) / N)
        p = r + e2 * chi[0]; t2 = [Q(0)] * K; t2[0] += 2 * e2 * p / n
        for l in range(1, K):
            s = a[l-1] ** 2 * chi[l-1] + b[l-1] ** 2 * chi[l]
            t2[l-1] += 2 * m[l-1] * s * a[l-1] ** 2 / n; t2[l] += 2 * m[l-1] * s * b[l-1] ** 2 / n
        r = ((n - 2) * r + 2 * p) / n; t = t2; c = g * g * N * om / n; first = False
    return r, t, c

def v_below(w, r, t, c):
    """is the V-block of E_wr <= r (all eigenvalues)?"""
    K, x, N = w["k"] - 1, w["x"], w["N"]; p, q = r - t[K-1] - c * x * x, r - c / N
    return all(r >= s for s in t[:K-1]) and p >= 0 and q >= 0 and p * q >= c * c * x * x / N

def words(w, u, length, used, visit, prob=Q(1), left=None):
    """depth-first over distinct non-probe matrices applied to the V-vector u (zero vectors are pruned: they stay zero)"""
    k, m, N, a, b, x, g = w["k"], w["m"], w["N"], w["a"], w["b"], w["x"], w["g"]; K = k - 1
    if left is None: left = size(w) - 2
    if length == 0: visit(u, prob, used, left); return
    ch = u[0]
    for l in range(1, K):
        for s in (1, -1):
            j = 2 * (l - 1) + (s < 0); y = a[l-1] * ch[l-1] + s * b[l-1] * ch[l]
            if y == 0 or m[l-1] <= used[j]: continue
            v = [Q(0)] * K; v[l-1] = y * a[l-1]; v[l] = s * y * b[l-1]
            words(w, (v, Q(0)), length - 1, used[:j] + (used[j] + 1,) + used[j+1:], visit, prob * Q(m[l-1] - used[j], left), left - 1)
    y = x * ch[K-1]; j = 2 * (K - 1)
    if y != 0 and N > used[j]:                 # a different e_r each time, so the old e-component never contributes again
        v = [Q(0)] * K; v[K-1] = g * y * x
        words(w, (v, g * y), length - 1, used[:j] + (used[j] + 1,), visit, prob * Q(N - used[j], left), left - 1)

def e_wo_phi(w):
    """<phi, E_wo phi>"""
    k, e2 = w["k"], w["eps"] ** 2; K, n = k - 1, size(w); u0 = ([Q(1)] + [Q(0)] * (K - 1), Q(0)); z = (0,) * (2 * (K - 1) + 1)
    s0 = []
    for r in range(k):
        acc = [Q(0)]
        def f(u, p, us, lf): acc[0] += p * (sum(c * c for c in u[0]) + u[1] ** 2)
        words(w, u0, r, z, f); s0.append(acc[0])
    tot = 1 + Q(2 * (n - k), n * (n - 1)) * e2 * sum(s0)
    for i in range(1, k + 1):
        for j in range(i + 1, k + 1):          # probes in places i<j, r1 letters between, r2 after
            r1, r2 = j - i - 1, k - j; acc = [Q(0)]     # E[c^2 (1+e2 tau)] - 1 = e2 E tau + E[(c^2-1)(1+e2 tau)], c = 1 - e2 <v_0,u>
            def g(u, p, us, lf):
                d = u[0][0]; c21 = -2 * e2 * d + e2 * e2 * d * d; acc[0] += p * c21
                def h(v, q, _u, _l): acc[0] += q * c21 * e2 * (sum(c * c for c in v[0]) + v[1] ** 2)
                if c21 != 0: words(w, u0, r2, us, h, p, lf)
            words(w, u0, r1, z, g); tot += Q(2, n * (n - 1)) * (acc[0] + e2 * s0[r2])
    return tot

def dense(w):
    """explicit matrices; E_wo and E_wr by brute force"""
    k, m, N, K = w["k"], w["m"], w["N"], w["k"] - 1; d, n = k + N, size(w); A = []
    def outer(v, s=1): return [[s * p * q for q in v] for p in v]
    def add(X, Y): return [[p + q for p, q in zip(r, s)] for r, s in zip(X, Y)]
    def unit(i, c=1): return [Q(c) if j == i else Q(0) for j in range(d)]
    phi = outer(unit(0)); lin = lambda p, i, q, j: [p * a + q * b for a, b in zip(unit(i), unit(j))]
    for s in (1, -1): A.append(outer(lin(1, 0, s * w["eps"], 1)))
    for l in range(1, K):
        for s in (1, -1): A += [add(phi, outer(lin(w["a"][l-1], l, s * w["b"][l-1], l + 1)))] * m[l-1]
    A += [add(phi, outer(lin(w["x"], K, 1, K + 1 + r), w["g"])) for r in range(N)] + [phi] * w["z"]; assert len(A) == n
    def mul(X, Y): return [[sum(p * q for p, q in zip(r, c) if p and q) for c in zip(*Y)] for r in X]
    def conj(X, B): return mul(mul(B, X), B)
    I = [unit(i) for i in range(d)]; Z = [[Q(0)] * d for _ in range(d)]; X = I
    for _ in range(k):
        S = Z
        for B in A: S = add(S, conj(X, B))
        X = [[p / n for p in r] for r in S]
    lay = {frozenset(): I}                      # sum over all orders of a subset
    for _ in range(k):
        new = {}
        for U, Y in lay.items():
            for i in range(n):
                if i not in U: V = U | {i}; new[V] = add(new.get(V, Z), conj(Y, A[i]))
        lay = new
    S = Z; f = 1
    for Y in lay.values(): S = add(S, Y)
    for i in range(k): f *= n - i
    return [[p / f for p in r] for r in S], X, A

def psd(M):
    M = [r[:] for r in M]; n = len(M)
    for i in range(n):
        if M[i][i] < 0: return False
        if M[i][i] == 0:
            if any(M[i]): return False
            continue
        for j in range(i + 1, n):
            f = M[j][i] / M[i][i]
            if f: M[j] = [p - f * q for p, q in zip(M[j], M[i])]
        for j in range(i + 1, n): M[i][j] = Q(0)
    return True

def cross_check():
    R = lambda *s: [Q(v) for v in s]
    T = [dict(k=2, m=[], N=3, z=1, a=[], b=[], x=Q(1, 3), g=Q(2), eps=Q(1, 5)), dict(k=3, m=[1], N=2, z=1, a=R("3/4"), b=R("2/3"), x=Q(1, 2), g=Q(5, 4), eps=Q(1, 3)),
         dict(k=3, m=[2], N=1, z=0, a=R("3/4"), b=R("1"), x=Q(1, 2), g=Q(5, 4), eps=Q(1, 3)), dict(k=4, m=[1, 1], N=2, z=0, a=R("3/4", "1"), b=R("2/3", "1/2"), x=Q(2, 3), g=Q(5, 4), eps=Q(1, 2)),
         dict(k=5, m=[1, 1, 1], N=1, z=0, a=R("3/4", "1", "4/5"), b=R("2/3", "1/2", "1"), x=Q(2, 3), g=Q(5, 4), eps=Q(1, 2))]
    for w in T:
        wo, wr, A = dense(w); n, N, K, x = size(w), w["N"], w["k"] - 1, w["x"]; r, t, c = e_wr(w); d = w["k"] + N
        P = [[Q(0)] * d for _ in range(d)]; P[0][0] = r
        for i in range(K): P[i+1][i+1] = t[i]
        for s in range(N):
            v = [Q(0)] * d; v[K] = x; v[K+1+s] = Q(1); P = [[P[i][j] + c * v[i] * v[j] / N for j in range(d)] for i in range(d)]
        assert P == wr, "E_wr"; assert wo[0][0] == e_wo_phi(w), "E_wo"; assert all(psd(B) for B in A)
        top = max(P[i][i] for i in range(d)) * 2
        for rr in (r, top): assert v_below(w, rr, t, c) == psd([[(rr if i == j else 0) - P[i][j] for j in range(1, d)] for i in range(1, d)])
        print("dense check k=%d n=%d d=%d: E_wr equal in all %d entries, <phi,E_wo phi> equal, all matrices PSD" % (w["k"], n, d, d * d), flush=True)

def load(path):
    J = json.load(open(path)); w = {s: J[s] for s in ("k", "m", "N", "z")}
    for s in ("a", "b"): w[s] = [Q(v) for v in J[s]]
    for s in ("x", "g", "eps"): w[s] = Q(J[s])
    assert J["n"] == size(w) and J["d"] == w["k"] + w["N"] and len(w["m"]) == w["k"] - 2 == len(w["a"]) == len(w["b"]); assert w["g"] > 0 and w["N"] >= 1 and w["z"] >= 0 and size(w) >= w["k"] and all(v >= 0 for v in w["m"])
    return w

def violates(w):
    r, t, c = e_wr(w); return v_below(w, r, t, c), e_wo_phi(w) - r, r

if __name__ == "__main__":
    fs = sys.argv[1:] or sorted(glob.glob(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "workspace", "s32_witness_k*.json"))); cross_check(); assert fs, "no witness files"
    for f in fs:
        w = load(f); ok, gap, r = violates(w)
        print("%s: k=%d n=%d d=%d ||E_wr||=<phi,E_wr phi>: %s, <phi,E_wo phi>-||E_wr|| = %.4g (exact, >0: %s)" % (os.path.basename(f), w["k"], size(w), w["k"] + w["N"], ok, float(gap), gap > 0), flush=True); assert ok and gap > 0
        big = dict(w, g=w["g"] * Q(11, 10)); sm = dict(w, g=w["g"] * Q(8, 10)); tw = dict(w, m=[v // 4 for v in w["m"]], N=w["N"] // 4)
        res = [(lambda v: v[0] and v[1] > 0)(violates(y)) for y in (big, sm, tw)]; print("   negative controls (g*1.1, g*0.8, multiplicities/4) accepted:", res, flush=True); assert not any(res)
    print("ALL PASS")
