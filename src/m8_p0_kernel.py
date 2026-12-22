"""Kernel form of the pruned L9 certificate P0 for m = 8, uniform in n.  Unknowns: S_n-invariant symmetric kernels
  k0(u,v) (multiplier A_0 = 1 - sum A_i) and k1(u,v) (multiplier A_k, letter k marked), u, v words of length <= 4 without repeated letters.
Word equations: for each word w (up to reversal)
  sum_{w=u*v} k0(u,v) - sum_{w=u*xv} k0(u,v) + sum_{w=u*xv} k1(u,v)[x marked] = coefficient of w in 1 +- n^8/(n)_8 S_8.
usage: m8_p0_kernel.py   (builds workspace/m8_p0_kernel.pkl in parallel)"""
import os, pickle, time
from concurrent.futures import ProcessPoolExecutor
from ncsos_lib import *
D, M_ = 4, 8
F_ = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'workspace', 'm8_p0_kernel.pkl')
def inj(w): return len(set(w)) == len(w)
def bas(marked, mu): return [b for b in basis(D, marked, mu) if inj(b[0])]
def pkey(l, r):
    def k(a, b):
        d = {}; f = lambda w: tuple(K if x == K else d.setdefault(x, len(d)) for x in w); return (f(a), f(b))
    return min(k(l, r), k(r, l), key=repr)
def row(t):
    marked, mu, i = t; B = bas(marked, mu); rows, cols = tableau(mu); T = rows[1:]; G = list(colgroup(cols)); p = B[i]; out = {}
    for j in range(i, len(B)):
        q = B[j]; d = {}
        for lm in placements(p, T):
            for s, g in G:
                for rm in placements(q, [[g[x] for x in r] for r in T]):
                    lw, rw = p[0], q[0]; lf = [x for x in lw if x != K and x not in lm]; rf = [x for x in rw if x != K and x not in rm]
                    C = list(set(lm.values()) | set(rm.values())); base = int(marked)+len(C); todo = [(0, x) for x in lf]+[(1, x) for x in rf]; A = [dict(lm), dict(rm)]
                    def rec(t, fresh):
                        if t == len(todo):
                            k = pkey(tuple(x if x == K else A[0][x] for x in lw), tuple(x if x == K else A[1][x] for x in rw)); d[k] = padd(d.get(k, ()), pscale(pff(base, fresh), s)); return
                        sd, x = todo[t]; used = set(A[sd].values())
                        for o in C+['f%d' % a for a in range(fresh)]:
                            if o not in used: A[sd][x] = o; rec(t+1, fresh)
                        A[sd][x] = 'f%d' % fresh; rec(t+1, fresh+1); del A[sd][x]
                    rec(0, 0)
        out[j] = {k: v for k, v in d.items() if v}
    return t, out
def equations():
    eqs = {}
    def rec(w, k):
        c = canon(w)
        if c not in eqs:
            e = {}; L = len(c)
            for i in range(L+1):
                u, v = c[:i][::-1], c[i:]
                if i <= D and L-i <= D and inj(u) and inj(v): z = ('0', pkey(u, v)); e[z] = e.get(z, 0)+1
                if i < L and i <= D and L-i-1 <= D:
                    x, v = c[i], c[i+1:]
                    if inj(u) and inj(v):
                        z = ('0', pkey(u, v)); e[z] = e.get(z, 0)-1; f = lambda q: tuple(K if y == x else y for y in q); z = ('1', pkey(f(u), f(v))); e[z] = e.get(z, 0)+1
            eqs[c] = {z: q for z, q in e.items() if q}
        if len(w) < 2*D+1:
            for x in range(k+1): rec(w+(x,), max(k, x+1))
    rec((), 0); return {w: e for w, e in eqs.items() if e}
def load():
    if os.path.exists(F_): return pickle.load(open(F_, 'rb'))
    keys = [(mk, mu) for mk in (False, True) for mu in SHAPES if bas(mk, mu)]; tab = {}
    with ProcessPoolExecutor(12) as ex:
        eq = ex.submit(equations)
        for (mk, mu, i), o in ex.map(row, [(mk, mu, i) for mk, mu in keys for i in range(len(bas(mk, mu)))]):
            for j, d in o.items(): tab[mk, mu, i, j] = d
        eq = eq.result()
    bl = []
    for mk, mu in keys:
        B = bas(mk, mu); bl.append((('Ak_' if mk else 'A0_')+(''.join(map(str, mu)) or '0'), mk, mu, B, [[tab[mk, mu, min(i, j), max(i, j)] for j in range(len(B))] for i in range(len(B))]))
    pickle.dump((bl, eq), open(F_, 'wb')); return bl, eq
if __name__ == '__main__':
    t = time.time(); bl, eq = load(); k0 = {k for b in bl if not b[1] for R in b[4] for d in R for k in d}; k1 = {k for b in bl if b[1] for R in b[4] for d in R for k in d}
    print('blocks', {b[0]: len(b[3]) for b in bl}); print('k0', len(k0), 'k1', len(k1), 'eqs', len(eq), 'deg', max(len(c)-1 for b in bl for R in b[4] for d in R for c in d.values()), '%.1fs' % (time.time()-t))
    seen = {}
    for e in eq.values():
        for z in e: seen[z] = seen.get(z, 0)+1
    print('keys in equations = keys in blocks:', {k for t, k in seen if t == '0'} == k0, {k for t, k in seen if t == '1'} == k1, '| each k1 in one equation:', all(c == 1 for (t, _), c in seen.items() if t == '1'), '| every eq has a k1 except ():', all(w == () or any(t == '1' for t, _ in e) for w, e in eq.items()), 'target present:', tuple(range(8)) in eq)
