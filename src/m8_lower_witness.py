"""Exact rational lower witnesses for m = 8, n = 8..13 (W_8 1 = lambda 1 with lambda < -1) and upper ones for n = 8, 9, 10 (lambda > 1).
A_i = I - beta(I - J/n) + beta n z_i z_i^T + kappa(1 z_i^T + z_i 1^T) [+ e(Pi E_i + E_i^T Pi)], z_i = e_i - 1/n.  This script only chooses the parameters
(by the three-term recurrence); the matrices are checked by m8_p0_verify_uniform.py.  usage: m8_lower_witness.py"""
import json, math, os
from fractions import Fraction as Fr
def rec(n, b, k2, m2):
    c, s, t = Fr(1), Fr(0), Fr(0)
    for _ in range(8): c, s, t = c-k2*s, c+(1-2*b)*s-m2*t, s+t
    return c
def dn(z, q): return Fr(math.isqrt(math.floor(z*q*q)), q)          # largest multiple of 1/q below sqrt z
out = dict(m=8, lower=[], upper=[])
for n in range(8, 14):
    best = min(((rec(n, b, k*k, 0), b, k) for b in (Fr(i, 40) for i in range(0, 41)) for k in [dn((1+b*(n-2))/(n-1), 1000)]), key=lambda r: r[0])
    out['lower'].append(dict(n=n, d=n, beta=str(best[1]), kappa=str(best[2]), e='0', value=str(best[0]))); print('lower', n, best[1:], float(best[0]))
for n in (8, 9, 10):
    best = max(((rec(n, b, k*k, 2*n*e*e/Fr((n-1)*(n-2))), b, k, e) for b in (Fr(i, 40) for i in range(0, 41)) for k in [dn((1+b*(n-2))/(n-1), 120)] for e in [dn((1-b)*(n-2)/Fr(n-3), 120)]), key=lambda r: r[0])
    out['upper'].append(dict(n=n, d=n+n*(n-1)//2, beta=str(best[1]), kappa=str(best[2]), e=str(best[3]), value=str(best[0]))); print('upper', n, best[1:], float(best[0]))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'workspace', 'm8_rational_witnesses.json'), 'w'), indent=1)
