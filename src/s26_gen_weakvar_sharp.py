"""Data for AutoMath/WeakVarK2Sharp/Data.lean: n = 39..49 from workspace/s23_k2_witness_n*.json, n = 50, 51 by rounding the formula of
src/s24_k2_uniform_pairs.py.  Every tuple is accepted only by the exact integer test of s26_model.conds."""
import json, math, os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import s26_model as M
WS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'workspace')
def par(n, g, w):
    ac, ca, ax, xa, cx, xc, xx = w; v = [F(1), g[0]-g[2], g[1]-g[2], g[2], ac-ax-xc+xx, ca-xa-cx+xx, ax-xx, xa-xx, cx-xx, xc-xx, xx]
    D = math.lcm(*[z.denominator for z in v]); return M.Par(n, *[int(z*D) for z in v])
def good(p, mu, f, r): return all(z > 0 for z in M.conds(p, mu, f, r)[0].values())
def from_formula(n, digits=7):
    from decimal import Decimal as Dc, getcontext
    getcontext().prec = 60; import s24_k2_uniform_pairs as S
    t = Dc(n).sqrt().sqrt(); w = [Dc(1), Dc('1.053')/t**3, -1/(Dc('.932')*t**4+Dc('18.822')*t**2), -(Dc('1.046')-Dc('.397')/t)/t**4]
    sig = (t**2/(Dc('2.437')+Dc('.246')*t-Dc('2.167')/t)).sqrt()
    wi = S.family(F(t))[1]; rd = lambda x: F(round(F(x)*10**digits), 10**digits)
    w7 = [rd(sig*Dc(z.numerator)/Dc(z.denominator)) for z in (x/F(wi[0]) for x in wi)]
    return w7
def fs(n, g, w):
    p = par(n, g, w); return M.step(p, M.step(p, M.ONE)).fs/float(p.D)**8
def solve(n):
    """g = phi + X / E as in the formula, rounded to 10 digits; g0 is then corrected so that <phi, T 1> is as small as possible"""
    w = from_formula(n); t = F(round(float(n)**.25*10**12), 10**12); X, E = kernel(t); g = [x/E for x in X]
    d = lambda x: F(round(x*10**9), 10**9); g = [d(x) for x in g]; step = F(1, 1000)
    for _ in range(6): f0, f1 = fs(n, g, w), fs(n, [g[0]+step]+g[1:], w); g[0] = d(g[0]-F(f0)*step/F(f1-f0))
    print(n, 'g', [float(x) for x in g], 'fs', fs(n, g, w)); return fit(n, g, w)
def kernel(t):
    import s24_k2_uniform_pairs as S
    X, E = S.build()[5:3:-1]; return [z(t) for z in X], E(t)
def fit(n, g, w):
    """smallest mu up to 1e-9 with T <= mu, best psi; returns (excess, data)"""
    p = par(n, g, w); lo, hi = (n*n*8*p.D**8)//10, 2*n*n*p.D**8; ok = lambda mu: all(M.conds(p, mu, 1, 0)[0][i] > 0 for i in ('a', 'b', 'r11', 'dr', 'ff', 'dt'))
    if not ok(hi): return None
    while hi-lo > hi//10**11:
        m = (lo+hi)//2
        if ok(m): hi = m
        else: lo = m
    mu = hi+hi//10**9; ex = lambda q: float(F(M.conds(p, mu, q.denominator, q.numerator)[0]['ex'], mu*n*(q.denominator**2+n*(n-1)*q.numerator**2)))
    a, b = F(-1, 1000), F(1, 1000)
    for _ in range(40):
        c, d = a+(b-a)*F(2, 5), a+(b-a)*F(3, 5); c, d = F(round(c*10**9), 10**9), F(round(d*10**9), 10**9)
        if ex(c) > ex(d): b = d
        else: a = c
    q = F(round(a*10**7), 10**7); return ex(q), p, mu, q
def data():
    out = []
    for n in range(39, 50):
        J = json.load(open(WS+'/s23_k2_witness_n%d.json' % n)); assert J['n'] == n
        p = par(n, [F(x) for x in J['g']], [F(x) for x in J['w']]); q = F(J['psi']); out.append((p, math.floor(F(J['mu'])*p.D**8), q.denominator, q.numerator))
    for n in (50, 51): ex, p, mu, q = solve(n); print(n, 'excess %.3e' % ex, p, q, flush=True); out.append((p, mu, q.denominator, q.numerator))
    return out
def shorten(p, mu, f, r):
    """round mu up to the fewest digits that pass"""
    for k in range(len(str(mu))-1, -1, -1):
        m = (mu//10**k+1)*10**k
        if good(p, m, f, r): return m, k
    return mu, 0
if __name__ == '__main__':
    rows = []
    for p, mu, f, r in data():
        assert good(p, mu, f, r), p.n; m, k = shorten(p, mu, f, r); assert good(p, m, f, r); assert not good(p._replace(n=30), m, f, r); assert not good(p, m*999//1000, f, r)
        rows.append((p, m//10**k, k, f, r)); print(p.n, 'PASS', m//10**k, k, f, r, flush=True)
    json.dump([dict(par=list(p), mu=[str(m), k], psi=[f, r]) for p, m, k, f, r in rows], open(WS+'/s26_data.json', 'w'), indent=1)
