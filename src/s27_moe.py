"""Moebius (matching) form.  Every S_n-invariant kernel is uniquely  K(u,v) = sum_{matchings m of letter slots, u_m = v_m} G(w_u, w_v, m).
Sufficient for K >= 0, for EVERY n >= 1 with no counting lemma:   G_c >= 0 for c >= 1  (matrix over (pattern, ordered c-subset)),  and
 G_0 + sum_{c>=1} S_c/(c! (n)_c) >= 0,  S_c = block sums of G_c over the slots,   because sum_X (f_X - mean)(f_X - mean)* >= 0.
blocks(KK, N, ...) returns these matrices as linear forms.  modes: 'm' as above ; 'e' exact level-1 condition G_1 + (level-1 part of G_2, G_3) >= 0."""
import s27_fit as FT; from s27_uniform import *; from itertools import permutations, combinations; from math import factorial
def slots(w): return list(dict.fromkeys(x for x in w if x != K))
def joinkey(w, w2, m):
    """key of a pair with patterns w, w2 whose slot p equals slot p2 for (p,p2) in m, all other letters different"""
    d = {b: a for a, b in m}; return key(w, tuple(x if x == K else d.get(x, ('b', x)) for x in w2))
def G(KF, w, w2, p, p2):
    c = len(p); s = 0
    for r in range(c+1):
        for S in combinations(range(c), r): s = s+KF[joinkey(w, w2, [(p[i], p2[i]) for i in S])]*(-1)**(c-r)
    return s
def patsf(f, dropw): return [w for w in reps(f) if (f, w) not in dropw]
def feats(f, c, dropw): return [(w, p) for w in patsf(f, dropw) for p in permutations(slots(w), c)]
def moeb(KF, f, n, dropw, ff, div):
    """list of (c, tag, features, matrix)"""
    N = n-(f == 'Ak'); out = []; W = patsf(f, dropw); G0 = [[G(KF, a, b, (), ()) for b in W] for a in W]; D = max(len(slots(w)) for w in W)
    for c in range(1, D+1):
        F = feats(f, c, dropw); M = [[G(KF, a, b, p, q) for b, q in F] for a, p in F]; ix = {w: i for i, w in enumerate(W)}; fc = ff(0 if f != 'Ak' else 1, c)
        if c <= 3:
            for i, (a, p) in enumerate(F):
                for j, (b, q) in enumerate(F): G0[ix[a]][ix[b]] = G0[ix[a]][ix[b]]+div(M[i][j], factorial(c)*fc)
        if c == 1: out.append((1, '', F, M))
        elif c == 2:
            I = [i for i, (w, p) in enumerate(F) if p[0] < p[1]]; J = [F.index((F[i][0], F[i][1][::-1])) for i in I]
            for s in (1, -1): out.append((2, '+' if s == 1 else '-', [F[i] for i in I], [[M[i][j]+M[i][jj]*s for j, jj in zip(I, J)] for i in I]))
        else: out.append((3, '', F, M))
    return [(0, '', [(w, ()) for w in W], G0)]+out
WF = {'S0': lambda n, c: 1., 'Ak': lambda n, c: float(n), 'T': lambda n, c: float(n*n), 'P': lambda n, c: c*n}
def nodalm(n, c, FK, noP):
    m = len(FK); KK = {f: {} for f in DEG if not (noP and f == 'P')}
    for i, (f, q) in enumerate(FK): v = np.zeros(m+1); v[i] = n**float(EXPO[f]-nlet(q)-(f == 'Ak')); KK[f][q] = v
    one = np.zeros(m+1); one[m] = 1.; eliminate(KK, dict(one=1., n2=float(n*n), cn=c*n, neg=-1., ff=fall(n), inv={1: 1., 2: .5}), 0*one, one*(n-1)/n, one*n*(n-1), -one); out = []
    for f in KK:
        N = n-(f == 'Ak')
        for cc, tag, F, M in moeb(KK[f], f, n, FT.DROPW, fall(n), lambda x, y: x/y if y else 0*x):
            I = [i for i, (w, _) in enumerate(F) if len(slots(w)) <= N and not (cc == 0 and w == () and f != 'T')]
            if not I or N < cc: continue
            l = [len(slots(F[i][0])) for i in I]; s = np.array([(WF[f](n, c)*float(n)**(2*x-cc))**.5 for x in l]); T = np.array([[M[i][j] for j in I] for i in I])*s[:, None, None]*s[None, :, None]
            if cc == 0 and f != 'T':                         # null vector with entry (n)_l at pattern w: use coordinates orthogonal to it instead of dropping ()
                J = [i for i, (w, _) in enumerate(F) if len(slots(w)) <= N]; l = [len(slots(F[i][0])) for i in J]; s = np.array([(WF[f](n, c)*float(n)**(2*x))**.5 for x in l]); T = np.array([[M[i][j] for j in J] for i in J])*s[:, None, None]*s[None, :, None]
                g = np.array([fall(N)(0, x) for x in l])/s; Z = np.linalg.svd(g[None])[2][1:].T; T = np.einsum('ia,ijp,jb->abp', Z, T, Z)
            if cc == 3: # regular representation of S_3: rotate to its three isotypic blocks (1, 2, 1); one copy of the 2-dimensional one
                P = [p for _, p in [F[i] for i in I]]; tri = np.ones((6, 1))/6**.5; sg = np.array([[np.linalg.det(np.eye(3)[list(p)])] for p in P])/6**.5; R = np.eye(6)-tri@tri.T-sg@sg.T; w, U = np.linalg.eigh(R); U = U[:, w > .5]
                for nm, Q in (('a', tri), ('b', U), ('c', sg)): out.append((f, (cc, nm), I, np.einsum('ia,ijp,jb->abp', Q, T, Q)))
                continue
            out.append((f, (cc, tag), I, T))
    return out, KK
if __name__ == '__main__':
    FT.nodal = nodalm; full = 'full' in sys.argv; FT.DROPW = set() if full else DW
    for n in map(int, sys.argv[1].split(',')):
        for noP in (False, True):
            if noP and n > 28: continue
            t = time.time(); FT.DROPW = set() if full or noP else DW; v = FT.solve([n], cfun, lambda n: [1.], noP=noP); print(n, 'noP' if noP else 'P', 't=%.3e' % v[0], v[2], 'max|z| %.1e' % np.abs(v[1]).max(), '%.1fs' % (time.time()-t), flush=True)
