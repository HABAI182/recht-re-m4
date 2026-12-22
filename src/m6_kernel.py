"""Kernel form of the L7 certificate, uniform in n.  Unknowns: S_n-invariant symmetric kernels
  k0(u,v) (multiplier A_0) and k1(u,v) (multiplier A_k, letter K marked), u,v words of length <=3.
Word equations (constant coefficients):  for each word w (up to reversal)
  sum_{w=u*v} k0(u,v) - sum_{w=u*xv} k0(u,v) + sum_{w=u*xv} k1(u,v)[x marked] = coefficient of w in 1 +- n^6/(n)_6 S_6 .
Positivity: M_lambda(n)[p,q] = <F_p|k|F_q>/|C(T)| PSD; its entries are integer polynomials in n, linear in k."""
import pickle
from ncsos_lib import *
import ncsos_lib as NL
F_ = r'D:\AutoMath\recht_re4\workspace\m6_kernel.pkl'
def pkey(l, r):
    """l = word u (not reversed), r = word v -> canonical key of the pair (swap-symmetric)"""
    def k(a, b):
        d = {}; f = lambda w: tuple(K if x == K else d.setdefault(x, len(d)) for x in w); return (f(a), f(b))
    return min(k(l, r), k(r, l), key=repr)
def pair_block(D, marked, mu):
    B = basis(D, marked, mu); rows, cols = tableau(mu); T = rows[1:]; G = list(colgroup(cols)); M = [[None]*len(B) for _ in B]
    for i, p in enumerate(B):
        for j in range(i, len(B)):
            q = B[j]; d = {}
            for lm in placements(p, T):
                for s, g in G:
                    for rm in placements(q, [[g[x] for x in r] for r in T]):
                        lw, rw = p[0], q[0]; lf = [x for x in dict.fromkeys(lw) if x != K and x not in lm]; rf = [x for x in dict.fromkeys(rw) if x != K and x not in rm]
                        C = list(set(lm.values()) | set(rm.values())); base = (1 if marked else 0)+len(C); todo = [(0, x) for x in lf]+[(1, x) for x in rf]; A = [dict(lm), dict(rm)]
                        def rec(t, fresh):
                            if t == len(todo):
                                k = pkey(tuple(x if x == K else A[0][x] for x in lw), tuple(x if x == K else A[1][x] for x in rw)); d[k] = padd(d.get(k, ()), pscale(pff(base, fresh), s)); return
                            sd, x = todo[t]; used = set(A[sd].values())
                            for o in C+['f%d' % a for a in range(fresh)]:
                                if o not in used: A[sd][x] = o; rec(t+1, fresh)
                            A[sd][x] = 'f%d' % fresh; rec(t+1, fresh+1); del A[sd][x]
                        rec(0, 0)
            M[i][j] = M[j][i] = {k: v for k, v in d.items() if v}
    return B, M
def equations():
    """w -> (list of (coef, ('0'|'1', key)))"""
    eqs = {}
    def rec(w, k):
        c = canon(w)
        if c not in eqs:
            e = {}; w_ = c; L = len(w_)
            for i in range(L+1):
                if i <= 3 and L-i <= 3: z = ('0', pkey(w_[:i][::-1], w_[i:])); e[z] = e.get(z, 0)+1
                if i < L and i <= 3 and L-i-1 <= 3:
                    u, x, v = w_[:i][::-1], w_[i], w_[i+1:]; z = ('0', pkey(u, v)); e[z] = e.get(z, 0)-1
                    z = ('1', pkey(tuple(K if y == x else y for y in u), tuple(K if y == x else y for y in v))); e[z] = e.get(z, 0)+1
            eqs[c] = {z: q for z, q in e.items() if q}
        if len(w) < 7:
            for x in range(k+1): rec(w+(x,), max(k, x+1))
    rec((), 0); return eqs
def load():
    if os.path.exists(F_): return pickle.load(open(F_, 'rb'))
    bl = [(('A0_' if not mk else 'Ak_')+(''.join(map(str, mu)) or '0'), mk, mu)+pair_block(3, mk, mu) for mk in (False, True) for mu in SHAPES]
    out = (bl, equations()); pickle.dump(out, open(F_, 'wb')); return out
if __name__ == '__main__':
    import time; t = time.time(); bl, eq = load(); k0 = {k for n, mk, _, B, M in bl if not mk for R in M for d in R for k in d}; k1 = {k for n, mk, _, B, M in bl if mk for R in M for d in R for k in d}
    print('k0', len(k0), 'k1', len(k1), 'eqs', len(eq), 'deg', max(len(c)-1 for b in bl for R in b[4] for d in R for c in d.values()), '%.1fs' % (time.time()-t))
    from collections import Counter
    seen = Counter(z for e in eq.values() for z in e if z[0] == '1'); print('each k1 in exactly one equation:', set(seen.values()) == {1} and len(seen) == len(k1), 'k1 per eq', Counter(sum(z[0] == '1' for z in e) for e in eq.values()), 'k1 coefs', Counter(c for e in eq.values() for z, c in e.items() if z[0] == '1'))
