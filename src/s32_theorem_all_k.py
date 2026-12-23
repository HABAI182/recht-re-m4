"""Theorem A: for every k >= 2, n >= 2^(3k^2+2k+8), d >= 2^(3k^2+2k+1)+k the second Recht-Re inequality fails.
Exact rational audit of every estimate of the proof (report, section 1) for k = 2..KMAX, and an end-to-end exact witness of the family for k = 2..5."""
import sys, os, math
from fractions import Fraction as Q
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import s32_weakvar_k_verify as V
KM = int(sys.argv[1]) if len(sys.argv) > 1 else 14
def prod(l):
    r = Q(1)
    for v in l: r *= v
    return r
def par(k):
    K = k - 1; f = [Q(0)] + [Q(1, 2 ** (3 * i + 2)) for i in range(1, K)] + [Q(0)]; Pi = prod(f[1:K]); L = Q(5, 2)   # f[0]=f[K]=0
    eta = Q(1, K * 2 ** (3 * K + 3)); s0 = L / Pi; x2 = eta / s0; S = s0 / x2; N = 2 ** (3 * k * k + 2 * k + 1); return K, f, Pi, L, eta, s0, x2, S, N
for k in range(2, KM + 1):
    K, f, Pi, L, eta, s0, x2, S, N = par(k); q5 = Q(5, 32); fs = Q(1, 2 ** (3 * K - 1)); r = Q(1, 8 * K); D = 2 * r; F = [prod(f[1:l+1]) for l in range(K)]
    T = lambda v: [f[i] * (v[i-1] if i else 0) + (f[i] / 4 + 4 * f[i+1]) * v[i] + f[i+1] * (v[i+1] if i < K - 1 else 0) for i in range(K)]
    z = [Q(0)] * (K - 1) + [Q(1)]                       # (a) z_j(i) = (T^j e_{K-1})(i) <= pi_j
    for j in range(1, K):
        z = T(z); pj = prod(f[K-j:K]); assert max(z) <= pj and all(z[i] == 0 for i in range(K - 1 - j))
    assert z[0] == Pi; assert max(T([Q(1)] * K)) <= q5
    kap = x2 * x2 + (2 * x2 + 1) / N; assert S * x2 * x2 == eta == r * fs / 2 and S * (2 * x2 + 1) / N <= r * fs / 2     # (b)
    chi, om, t, w = [Q(1)] * K, 1 + x2, None, None      # (c) exact with-replacement recursion
    for j in range(1, k + 1):
        t = T(chi); w = S * om; chi = t[:]; chi[K-1] += w * x2; om = x2 * t[K-1] + w * kap
        if j <= K: assert om <= D * fs * F[j-1], (k, j)
    norm = max(t) + w * (x2 + Q(1, N)); assert norm < Q(3, 4), float(norm)
    n = 2 ** (3 * k * k + 2 * k + 8); sq = Q(3953, 10000); assert sq ** 2 >= q5
    rep = Q(0) if K == 1 else Q(625, 16) * Q(101, 100) * (K - 1) * sum(v * v for v in f) * sum(math.comb(rr, 2) * q5 ** (rr - 2) for rr in range(2, K + 1))
    low = Q(K * (K + 1), 2) * (1 - Q(K + 3, n)) * L - rep - 2 * (K + Q(101, 100) * sum((K - rr) * sq ** rr for rr in range(1, K)))
    assert low > 0; assert n >= 128 * N and (K == 1 or Q(n, 2 * ((n - 2 - N) // (2 * (K - 1)))) <= Q(101, 100) * (K - 1))
    print("k=%d: ||Phi^k(I)|V|| <= %.3f, lower bound for F: %.3f, log2 N=%d, log2 n=%d" % (k, norm, low, 3 * k * k + 2 * k + 1, 3 * k * k + 2 * k + 8), flush=True)
def rsqrt(v, bits=220):                                # rational approximation of sqrt(v)
    return Q(math.isqrt(int(v * 4 ** bits)), 2 ** bits)
for k in range(2, 6):
    K, f, Pi, L, eta, s0, x2, S, N = par(k); n = 2 ** (3 * k * k + 2 * k + 8) + 12345; m = (n - 2 - N) // (2 * (K - 1)) if K > 1 else 0
    h = [rsqrt(n * f[i] / (8 * m)) for i in range(1, K)]; w = dict(k=k, m=[m] * (K - 1), N=N, z=n - 2 - N - 2 * m * (K - 1), a=[2 * rsqrt(v) for v in h], b=[rsqrt(v) for v in h], x=rsqrt(x2), g=rsqrt(S * n / N), eps=Q(1, 2 ** (20 + n.bit_length())))
    ok, gap, r = V.violates(w); Fv = gap / w["eps"] ** 2 * n * (n - 1) / 2; print("family member k=%d, n=2^%d+12345: ||E_wr|| = phi-entry: %s, F = %.4f > 0" % (k, 3 * k * k + 2 * k + 8, ok, float(Fv)), flush=True); assert V.size(w) == n and ok and gap > 0
print("ALL PASS")
