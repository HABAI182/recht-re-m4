"""Upper bound (relaxation) for mu*(al,be) = sup lam_max(P + al A_k^2 + be A_k)/n under T <= n^2, from marked moments of an eigenvector eta; compare with mu_crit of s27_marked.
usage: n al,be ..."""
from s27_marked import *
import s27_marked as MM
from ncsos_lib import words, rgs
def mcanon(w):
    f = lambda w: (lambda d: tuple(x if x == K else d.setdefault(x, len(d)) for x in w))({}); return min(f(w), f(tuple(w)[::-1]), key=repr)
def madd(d, w, c): q = mcanon(w); d[q] = d.get(q, 0)+c
def msum(d, l, mid, r, n, c):                     # sum over one or two letters in mid (letters 0,1), letters may equal k
    C_ = sorted((set(l)|set(r))-{K}, key=repr); m = max(mid)+1
    def rec(a, fr, mult):
        if len(a) == m: madd(d, tuple(l)+tuple(a[i] for i in mid)+tuple(r), c*mult); return
        for x in [K]+C_+['f%d' % i for i in range(fr)]: rec(a+[x], fr, mult)
        rec(a+['f%d' % fr], fr+1, mult*(n-1-len(C_)-fr))
    rec([], 0, 1.)
def Rm(d, l, r, n, al, be, c): msum(d, l, (0, 0), r, n, c); madd(d, tuple(l)+(K, K)+tuple(r), c*al); madd(d, tuple(l)+(K,)+tuple(r), c*be)
def jblock(n):
    """A_j-localizer, j != k, on the words of length <= 2 with S_(n-2)-trivial coefficient"""
    B = [(w, j) for w in words(2, True) for j in [None]+sorted(set(w)-{K})]; E = [[None]*len(B) for _ in B]
    for a, (w, j) in enumerate(B):
        for b, (v, i) in enumerate(B):
            d = {}; lf = [(0, s) for s in sorted(set(w)-{K}) if s != j]; rf = [(1, s) for s in sorted(set(v)-{K}) if s != i]; A = [{j: 'j'} if j is not None else {}, {i: 'j'} if i is not None else {}]; todo = lf+rf
            def rec(t, fr, mult):
                if t == len(todo): madd(d, tuple(x if x == K else A[0][x] for x in w)[::-1]+('j',)+tuple(x if x == K else A[1][x] for x in v), mult); return
                sd, s = todo[t]
                for o in ['j']+['f%d' % q for q in range(fr)]:
                    if o not in A[sd].values(): A[sd][s] = o; rec(t+1, fr, mult); del A[sd][s]
                A[sd][s] = 'f%d' % fr; rec(t+1, fr+1, mult*(n-2-fr)); del A[sd][s]
            rec(0, 0, 1.); E[a][b] = d
    # independent spanning set: 'None' versions of words that contain letters are sums including j; keep all, remove nothing (PSD of a Gram matrix of a spanning family)
    return ('Aj', (), B, E)
def mblocks(n, al, be, mu):
    out = [jblock(n)]
    for fam, hi in (('S', 3), ('K', 2), ('R', 2)):
        for sh, (B, M) in MM._tab(True).items():
            I = [i for i, (w, _) in enumerate(B) if len(w) <= hi]
            if not I: continue
            E = [[{} for _ in I] for _ in I]
            for a, i in enumerate(I):
                for b, j in enumerate(I):
                    d = E[a][b]
                    for (u, v), pl in M[i, j].items():
                        x = pev(pl, n); r = tuple(reversed(u))
                        if not x: continue
                        if fam == 'S': madd(d, r+v, x)
                        elif fam == 'K': madd(d, r+(K,)+v, x)
                        else: madd(d, r+v, x*mu*n); Rm(d, r, v, n, al, be, -x)
            out.append((fam, sh, I, E))
    return out
def val(n, al, be, mu):
    C.S.blocks = lambda *a: mblocks(n, al, be, mu); E = []
    for u in words(4, True): d = {}; madd(d, u, mu*n); Rm(d, (), u, n, al, be, -1); E.append(d)
    ob = {(): -n*n*1.}; msum(ob, (), (0, 1, 1, 0), (), n, 1.); return C.prob(n, [], 0, E, ob, null=0)[:2]
if __name__ == '__main__':
    n = int(sys.argv[1]); c = ((n**.5+1)/2)**.5; ob = {(): n*(n-1), (0, 1, 1, 0): -n*(n-1)}
    for q in sys.argv[2:]:
        t = time.time(); al, be = map(float, q.split(',')); lo, hi = c-abs(al)*.1-abs(be)*.1, max(c, 1+al+be)+.1*(abs(al)+abs(be))+.02
        for _ in range(11):
            m = (lo+hi)/2; v = val(n, al, be, m); lo, hi = (m, hi) if v[0] < 0 else (lo, m)
        top = hi; C.S.blocks = lambda n, fams, c, *a: MM.blocksM(n, fams, c); L, Hh = top-.03, top+.03
        for _ in range(9):
            m = (L+Hh)/2; MM.PAR[:] = [al, be, m]; v = C.prob(n, ['S0', 'Ak', 'T', 'P', 'RK'], c, [], ob); L, Hh = (m, Hh) if v[0] > 0 else (L, m)
        print(n, 'alpha %g beta %g' % (al, be), 'mu* <= %.5f' % top, 'mu_crit %.5f' % L, 'slack %+.5f %s' % (L-top, 'HELPS' if L > top else 'no'), '%.0fs' % (time.time()-t), flush=True)
