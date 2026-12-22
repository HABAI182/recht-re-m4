"""Indicator-frame certificates.  K_f(u,v) = sum_c sum_{i,j} G_(f,c)[i,j] * 1[u at p_i = v at p_j],  i = (pattern, ordered c-subset of letter slots), G >= 0.
Such a kernel is a sum over X of rank-one forms for EVERY n (no counting, no lower bound on n).  Mode (per level c = 1): 'i' plain indicator, 'z' centred indicator 1[a = x] - 1/N.
c = 2 plain or centred (projection onto pair functions with zero marginals), c = 3 plain.  c = 0 always: constant functions.  G_c is split by S_c-parity for c = 2, c = 3.
usage: mode n,n,...   mode = 2 letters for c = 1, 2 (z / i)"""
import s27_fit as FT; from s27_uniform import *; from itertools import permutations
def feats(f, c, dropw):
    out = []
    for w in reps(f):
        if (f, w) in dropw: continue
        L = sorted(set(w)-{K}); out += [(w, p) for p in permutations(L, c)]
    return out
def pval(X, Y, c, mode, N):
    """kernel of the frame family on two injective c-tuples: sum over frames"""
    if mode == 'i' or c == 0: return 1. if X == Y else 0.
    if c == 1: return (X == Y)-1./N
    e = lambda a, b: float(a == b); s = sum(e(a, b) for a in X for b in Y)              # c = 2: projection onto functions of (x,y), x != y, with zero marginals
    a, b = X; p, q = Y
    # solve: K = d(X,Y) + al*(same-slot matches) + be*(cross matches) + ga ; coefficients from zero marginals
    al = -(N-1.)/(N*(N-2.)); be = -1./(N*(N-2.)); ga = 2./(N*(N-2.))/1. if 0 else 0.
    return None
def sym2(X, Y, N, par, mode):
    """parity par = +1/-1 pair kernel d(X,Y) + par d(X,Y'), centred if mode z"""
    a, b = X; p, q = Y; d = float(X == Y)+par*float(X == (q, p))
    if mode == 'i': return d
    m = [[float(x == y) for y in Y] for x in X]
    if par == 1: return d-(sum(map(sum, m)))/(N-2)+2./((N-1)*(N-2))
    return d-(m[0][0]-m[0][1]-m[1][0]+m[1][1])/N
def problem(n, c, FK, mode, dropw, drop, noP):
    """rows of equalities K_f(q) - sum G = 0 and PSD block list"""
    B, KK = nodal(n, c, FK, noP) if 0 else (None, None); m = len(FK); KK = {f: {} for f in DEG if not (noP and f == 'P')}
    for i, (f, q) in enumerate(FK): v = np.zeros(m+1); v[i] = n**float(EXPO[f]-nlet(q)-(f == 'Ak')); KK[f][q] = v
    one = np.zeros(m+1); one[m] = 1.; eliminate(KK, dict(one=1., n2=float(n*n), cn=c*n, neg=-1., ff=fall(n), inv={1: 1., 2: .5}), 0*one, one*(n-1)/n, one*n*(n-1), -one); blocks = []; eqs = []
    for f in KK:
        N = n-(f == 'Ak'); wf = {'S0': 1., 'Ak': float(n), 'T': float(n*n), 'P': c*n}[f]; con = {q: [] for q in KEYS[f]}
        for cc in range(0, DEG[f]+1):
            if N < cc or (f, cc) in drop: continue
            for par in ((1, -1) if cc == 2 else (1,)):
                F = feats(f, cc, dropw)
                if cc == 2: F = [x for x in F if x[1][0] < x[1][1]]
                F = [x for x in F if len(set(x[0])-{K}) <= N]
                if not F: continue
                md = 'i' if cc in (0, 3) else mode[cc-1]
                if md == 'z' and ((cc == 1 and N < 2) or (cc == 2 and (N < 3 or (par == 1 and N < 4)))): continue
                l = [len(set(w)-{K}) for w, _ in F]; s = np.array([(wf*float(n)**(2*x-cc))**-.5 for x in l])
                # null vector: the all-ones vector (scalar point) must be killed: value of F_X' 1
                nul = None
                if f != 'T' and (cc == 0 or md == 'i') and not (cc == 2 and par == -1): nul = np.array([fall(N)(cc, x-cc) for x in l])/s
                Z = np.eye(len(F)) if nul is None else np.linalg.svd(nul[None])[2][1:].T
                if not Z.shape[1]: continue
                b = len(blocks); C_ = (s[:, None]*Z); blocks.append((f, cc, par, F, C_))
                for q in KEYS[f]:
                    u, v = q; a = jpat(u, ())[0]; vv = jpat(v, ())[0]; A = np.zeros((len(F), len(F))); hit = False
                    if nlet(q) > N: continue
                    lu = list(dict.fromkeys(x for x in u if x != K)); lv = list(dict.fromkeys(x for x in v if x != K))
                    for i, (w, p) in enumerate(F):
                        if w != a: continue
                        X = tuple(lu[t] for t in p)
                        for j, (w2, p2) in enumerate(F):
                            if w2 != vv: continue
                            Y = tuple(lv[t] for t in p2); x = sym2(X, Y, N, par, md) if cc == 2 else pval(X, Y, cc, md, N); 
                            if x: A[i, j] += x; hit = True
                    if hit: A = C_.T@(A+A.T)@C_/2; con[q].append((b, A))
        for q in KEYS[f]:
            if nlet(q) <= N: eqs.append((KK[f][q], con[q], float(n)**(nlet(q)+(f == 'Ak')-EXPO[f])))
    return eqs, blocks
def solve1(n, c, mode, dropw=frozenset(), drop=(), noP=False, tol=1e-9):
    FK = freekeys(not noP); eqs, bl = problem(n, c, FK, mode, dropw, drop, noP); m = len(FK); off = []; nv = m
    for b in bl: k = b[4].shape[1]; off.append(nv); nv += k*(k+1)//2
    nv += 1; rows, cols, vals, rhs = [], [], [], []; r = 0
    for kv, con, sc in eqs:
        nz = np.nonzero(np.abs(kv[:-1]) > 1e-15)[0]; rows += [r]*len(nz); cols += list(nz); vals += list(kv[nz]*sc)
        for b, A in con:
            k = A.shape[0]; J, I = np.tril_indices(k)              # I <= J : upper triangle
            e = off[b]+J*(J+1)//2+I; v = -np.where(I == J, A[I, J], 2*A[I, J])*sc; g = np.abs(v) > 1e-15; rows += [r]*g.sum(); cols += list(e[g]); vals += list(v[g])
        rhs.append(-kv[-1]*sc); r += 1
    cones = [clarabel.ZeroConeT(r)]
    for b, o in zip(bl, off):
        k = b[4].shape[1]
        for J in range(k):
            for I in range(J+1):
                rows.append(r); cols.append(o+J*(J+1)//2+I); vals.append(-1. if I == J else -2**.5); rhs.append(0.)
                if I == J: rows.append(r); cols.append(nv-1); vals.append(1.)
                r += 1
        cones.append(clarabel.PSDTriangleConeT(k))
    rows.append(r); cols.append(nv-1); vals.append(1.); rhs.append(1.); r += 1; cones.append(clarabel.NonnegativeConeT(1))
    A = sparse.csc_matrix((vals, (rows, cols)), shape=(r, nv)); q = np.zeros(nv); q[-1] = -1.; st = clarabel.DefaultSettings(); st.verbose = False; st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol; st.max_iter = 300; st.max_threads = 1
    o = clarabel.DefaultSolver(sparse.csc_matrix((nv, nv)), q, A, np.array(rhs), cones, st).solve(); x = np.array(o.x); return x[-1], str(o.status), [(b[0], b[1], b[2], b[4].shape[1]) for b in bl], x, bl
if __name__ == '__main__':
    for n in map(int, sys.argv[2].split(',')):
        t = time.time(); v = solve1(n, cfun(n), sys.argv[1]); print(sys.argv[1], n, 't=%.3e' % v[0], v[1], v[2] if n == 37 else '', '%.1fs' % (time.time()-t), flush=True)
