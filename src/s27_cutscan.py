"""For R = P + b S + g S^2/n: sharp constant mu* (sign change of min L(T)-n^2 for an eigenvector of R), then the Level 3 margin at n with that cut added to P <= c n.
usage: n b,g b,g ...   (margin > 0 : Level 3 becomes feasible at n)"""
from s27_cuts import *; from ncsos_lib import words
def val(n, b, g, mu):
    CUT.clear(); CUT['R'] = (b, g, mu); E = []
    for u in words(4, False): d = {}; add(d, u, mu*n); radd(d, (), u, n, b, g, -1); E.append(d)
    ob = {(): -n*n}; inner(ob, (), (), n, (0, 1, 1, 0), 1); return prob(n, ['S0', 'Ak', 'R'], 0, E, ob, null=0)[:2]
def mustar(n, b, g):
    lo, hi = 1+b+g, 2.0+2*abs(b)+2*abs(g)
    for _ in range(14):
        m = (lo+hi)/2
        if val(n, b, g, m)[0] < 0: lo = m
        else: hi = m
    return lo, hi
if __name__ == '__main__':
    n = int(sys.argv[1]); c = ((n**.5+1)/2)**.5; ob = {(): n*(n-1), (0, 1, 1, 0): -n*(n-1)}
    for q in sys.argv[2:]:
        b, g = map(float, q.split(',')); lo, hi = mustar(n, b, g); CUT.clear(); CUT['R'] = (b, g, hi); v = prob(n, ['S0', 'Ak', 'T', 'P', 'R'], c, [], ob); w = prob(n, ['S0', 'Ak', 'T', 'R'], c, [], ob)
        print(n, 'R=P%+gS%+gS2/n' % (b, g), 'mu* %.5f' % hi, 'margin with P %.3e' % v[0], v[1], '| alone %.3e' % w[0], w[1], flush=True)
