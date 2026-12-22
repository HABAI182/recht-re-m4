"""Marked cuts R_k = P + al A_k^2 + be A_k <= mu n, |u| <= 2 (marked words), added to Level 3 + sharp P-cut at n.
mu_crit = largest mu for which the certificate exists.  A valid cut needs mu >= mu_low = value at the extremal simplex tuple of Lemma K; helpful only if mu_crit > mu_low."""
from s27_schur import *
import s27_schur as H
PARTS['RK'] = [(0, 0, 2)]; PAR = [0, 0, 0]; _f2 = H.func2; _tab = H.table
def func2(fam, s, u, t, v, n, c):
    if fam != 'RK': return _f2(fam, s, u, t, v, n, c)
    al, be, mu = PAR; d = {}; r = tuple(reversed(u)); add(d, r+v, mu*n)
    add(d, r+(K, K)+v, -(1+al)); add(d, r+(K,)+v, -be)
    C_ = sorted((set(u)|set(v))-{K}); [add(d, r+(x, x)+v, -1) for x in C_]; add(d, r+('f', 'f')+v, -(n-1-len(C_))); return d
H.func2 = func2
def blocksM(n, fams, c):
    out = []
    for fam in fams:
        mk = fam in ('Ak', 'RK'); memo = {}
        for mu, (B, M) in _tab(mk).items():
            I = [(t, i) for t, lo, hi in PARTS[fam] for i, (w, _) in enumerate(B) if lo <= len(w) <= hi]
            if not I: continue
            E = [[None]*len(I) for _ in I]
            for a, (s, i) in enumerate(I):
                for b, (t, j) in enumerate(I):
                    d = {}
                    for pt, pl in M[i, j].items():
                        x = pev(pl, n)
                        if not x: continue
                        if pt not in memo: memo[pt] = func2(fam, s, pt[0], t, pt[1], n, c)
                        for p, q in memo[pt].items(): d[p] = d.get(p, 0)+x*q
                    E[a][b] = d
            out.append((fam, mu, I, E))
    return out
if __name__ == '__main__':
    n = int(sys.argv[1]); c = ((n**.5+1)/2)**.5; ob = {(): n*(n-1), (0, 1, 1, 0): -n*(n-1)}; C.S.blocks = lambda n, fams, c, *a: blocksM(n, fams, c)
    for q in sys.argv[2:]:
        al, be = map(float, q.split(',')); low = c+(al*c+be*(c**.5*n**-.25))/n; lo, hi = low-.03, low+.03
        for _ in range(10):
            m = (lo+hi)/2; PAR[:] = [al, be, m]; v = C.prob(n, ['S0', 'Ak', 'T', 'P', 'RK'], c, [], ob); lo, hi = (m, hi) if v[0] > 0 else (lo, m)
        print(n, 'alpha %g beta %g' % (al, be), 'mu_crit %.5f' % lo, 'mu_low %.5f' % low, 'gap mu_crit-mu_low %+.5f' % (lo-low), 'mu_(n-1) %.5f' % ((((n-1)**.5+1)/2)**.5*(n-1)/n if al == -1 and be == 0 else 0), flush=True)
