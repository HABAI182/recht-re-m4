"""Level 3 (words of total degree <= 6) with Schur-complement cuts.  Family = list of parts (tag, lo, hi) over words of length <= 3 (marked letter allowed for Ak).
 YS: [[c n, Y*],[Y, 1]] >= 0, Y = col(A_a)      index  u (tag 0)  and (a)+v (tag 1):    c n u*u' ; u* A_a v (0,1) ; d_aa' v*v' (1,1)
 XS: [[n^2, X*],[X, 1]] >= 0, X = col(A_a A_b)  index  u (tag 0)  and (a,b)+v (tag 1):  n^2 u*u' ; u* (A_a A_b)* v = u* A_b A_a v ; d d v*v'   (entered with scale n: X/n)"""
import sys, os, time, pickle
from s27_sdp import *
from s24_k2_pairblocks import jpat, basis, tableau, colgroup, placements, padd, pscale, pff, SHAPES
DIR = r'D:\AutoMath\recht_re4\workspace\scratch\s27'
def acc(d, lw, lm, rw, rm, marked, coef):               # as in s24_k2_pairblocks, but the ordered joint pattern is kept
    lf = [s for s in dict.fromkeys(lw) if s != K and s not in lm]; rf = [s for s in dict.fromkeys(rw) if s != K and s not in rm]; C = sorted(set(lm.values())|set(rm.values())); base = int(marked)+len(C)
    todo = [(0, s) for s in lf]+[(1, s) for s in rf]; A = [dict(lm), dict(rm)]
    def rec(i, fresh):
        if i == len(todo): q = jpat([x if x == K else A[0][x] for x in lw], [x if x == K else A[1][x] for x in rw]); d[q] = padd(d.get(q, ()), pscale(pff(base, fresh), coef)); return
        side, s = todo[i]; used = set(A[side].values())
        for o in C+['f%d' % j for j in range(fresh)]:
            if o not in used: A[side][s] = o; rec(i+1, fresh)
        A[side][s] = 'f%d' % fresh; rec(i+1, fresh+1); del A[side][s]
    rec(0, 0)
def table(marked):
    f = DIR+r'\opb_%d.pkl' % marked
    if os.path.exists(f): return pickle.load(open(f, 'rb'))
    out = {}
    for mu in SHAPES[:7]:
        B = basis(3, marked, mu); rows, cols = tableau(mu); T = rows[1:]; G = list(colgroup(cols)); M = {}
        for i, p in enumerate(B):
            for j, q in enumerate(B):
                d = {}
                for lm in placements(p, T):
                    for s, g in G:
                        for rm in placements(q, [[g[x] for x in r] for r in T]): acc(d, p[0], lm, q[0], rm, marked, s)
                M[i, j] = {k: v for k, v in d.items() if v}
        out[mu] = (B, M)
    pickle.dump(out, open(f, 'wb')); return out
PARTS = {'S0': [(0, 0, 3)], 'Ak': [(0, 0, 2)], 'T': [(0, 0, 1)], 'P': [(0, 0, 2)], 'YS': [(0, 0, 3), (1, 1, 3)], 'XS': [(0, 0, 2), (1, 2, 3)], 'XS3': [(0, 0, 3), (1, 2, 3)]}
def func2(fam, s, u, t, v, n, c):
    if fam in ('S0', 'Ak', 'T', 'P'): return func(fam, u, v, n, c)
    d = {}; r = tuple(reversed(u))
    if fam == 'YS':
        if s == 0 and t == 0: add(d, r+v, c*n)
        elif s == 0: add(d, r+v, 1.)                            # u* A_a v'  with v = (a)+v'
        elif t == 0: add(d, r+v, 1.)
        elif u[0] == v[0]: add(d, tuple(reversed(u[1:]))+v[1:], 1.)
    else:
        if s == 0 and t == 0: add(d, r+v, 1.*n)
        elif s == 0: add(d, r+(v[1], v[0])+v[2:], 1.)           # u* A_b A_a v'
        elif t == 0: add(d, tuple(reversed(u[2:]))+(u[0], u[1])+v, 1.)
        elif u[:2] == v[:2]: add(d, tuple(reversed(u[2:]))+v[2:], 1.*n)
    return d
def blocks2(n, fams, c):
    out = []
    for fam in fams:
        mk = fam == 'Ak'; memo = {}
        for mu, (B, M) in table(mk).items():
            I = [(t, i) for t, lo, hi in PARTS[fam] for i, (w, _) in enumerate(B) if lo <= len(w) <= hi]
            if not I or n-mk < sum(mu)+(mu[0] if mu else 0): continue
            E = [[None]*len(I) for _ in I]
            for a, (s, i) in enumerate(I):
                for b, (t, j) in enumerate(I):
                    d = {}
                    for pt, pl in M[i, j].items():
                        x = pev(pl, n)
                        if not x: continue
                        k = (s, t, pt)
                        if k not in memo: memo[k] = func2(fam, s, pt[0], t, pt[1], n, c)
                        for p, q in memo[k].items(): d[p] = d.get(p, 0)+x*q
                    E[a][b] = d
            out.append((fam, mu, I, E))
    return out
import s27_cuts as C
if __name__ == '__main__':
    for n in map(int, sys.argv[1].split(',')):
        c = ((n**.5+1)/2)**.5; ob = {(): n*(n-1), (0, 1, 1, 0): -n*(n-1)}
        for f in sys.argv[2:]:
            t = time.time(); C.S.blocks = lambda n, fams, c, *a: blocks2(n, fams, c); v = C.prob(n, f.split(','), c, [], ob); w = C.prob(n, f.split(','), c, [], ob, a=(.5, 0.)); asym = max(abs(sum(E[i][j].values())-sum(E[j][i].values())) for _, _, I, E in blocks2(n, f.split(','), c) for i in range(len(I)) for j in range(len(I)))
            print(n, f, 'margin %.3e' % v[0], v[1], '%.3e' % w[0], w[1], 'asym %.1e' % asym, '%.0fs' % (time.time()-t), flush=True)
