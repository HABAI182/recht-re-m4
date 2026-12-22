"""Explicit all-k family; exact/hi-precision evaluation of every quantity in the proof.
Nodes i=1..kap (kap=k-1): mu_i=c i^2, H=diag(1/mu_i); l_i = 2(-1)^(i-1)(kap!)^2/((kap-i)!(kap+i)!); pi_i ~ |l_i|/mu_i;
y_i=sqrt(pi_i); g_i = x' sgn_i sqrt(pi_i) mu_i^kap.  B: M copies of H, N matrices beta(g+e_r)(g+e_r)^T, two probes.
Work with squared data, so everything below is a function of pi_i, mu_i only (rational if c is)."""
import sys, math
from fractions import Fraction as Q
from mpmath import mp, mpf
mp.dps = 60
def data(k, c):
    K = k - 1; f = math.factorial
    l = [Q(2 * (-1) ** (i - 1) * f(K) ** 2, f(K - i) * f(K + i)) for i in range(1, K + 1)]
    mu = [c * i * i for i in range(1, K + 1)]
    Lam = sum(abs(a) / m for a, m in zip(l, mu)); pi = [abs(a) / m / Lam for a, m in zip(l, mu)]
    sg = [1 if a > 0 else -1 for a in l]
    return K, l, mu, Lam, pi, sg
for k in range(2, 13):
    c = Q(8) * Q(math.isqrt(k * 10 ** 12) + 1, 10 ** 6)       # rational c >= 8 sqrt k
    K, l, mu, Lam, pi, sg = data(k, c)
    assert sum(l) == 1 and all(abs(a) <= 2 for a in l) and sum(pi) == 1
    mom = [sum(s * p * m ** (K - j) for s, p, m in zip(sg, pi, mu)) for j in range(K)]   # <g,H^j y>/x'
    assert all(v == 0 for v in mom[:-1]) and mom[-1] == 1 / Lam
    C = mom[-1]; assert C >= Q(3, 10) * c and C * C >= Q(576, 100) * k
    R = sum(p * m ** (2 * K) for p, m in zip(pi, mu)); assert R <= mu[-1] ** (2 * K)
    S = Q(5, 2)
    Lbar = S * R * Q(2718282, 10 ** 6) / C ** 2
    sqN = math.ceil(24 * 2 ** k * Lbar ** 2)
    print(k, "log10 R=%.2f" % mp.log10(mpf(R.numerator) / R.denominator), "log10 N needed by proof=%.1f" % (2 * mp.log10(sqN)),
          "log10 (384k^5)^(4(k-1))=%.1f" % (4 * (k - 1) * math.log10(384 * k ** 5)), sqN <= (384 * k ** 5) ** (2 * (k - 1)))
