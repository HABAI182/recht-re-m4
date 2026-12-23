"""Uniform fit with positivity at nodes: M_ij(n) = n^(e-l_i-l_j) * (polynomial of degree d in 1/n) ; the word identity holds for all n; M_F(n) >= t W at the nodes.
 usage: n0 n1 d spec [nodes]"""
from s31_k2_pos_sdp import *
SPEC['s'] = (dict(S0=W3, Ak=[(), (0,), (1,), (0, 1), (1, 2)], T=T1, P=[(), (0,), (0, 1)]), {('Ak', (2,)), ('Ak', (1, 1)), ('P', (2,)), ('P', (1, 1))})
SPEC['s2'] = (SPEC['s'][0], SPEC['s'][1]|{('S0', (3,)), ('S0', (2, 1)), ('S0', (1, 1, 1))})
SPEC['f2'] = (SPEC['full'][0], {('S0', (3,)), ('S0', (2, 1)), ('S0', (1, 1, 1))})
DEN = {(): (1, 2), (1,): (2, 3), (1, 1): (3, 3), (2,): (1, 1, 2, 4), (3,): (2, 3, 4), (2, 1): (1, 3, 5), (1, 1, 1): (4, 5)}      # poles of M_F as a function of the kernel
USEDEN = os.environ.get('S31_DEN', '1') == '1'; MARKS = {}
DMAX = 99
def dvec(P, n):                       # factor 1/den_F(n) for every variable
    r = np.ones(P.N)
    if USEDEN:
        for (o, m, st), b in zip(P.off, P.M.blocks): r[o:o+m*(m+1)//2] = 1/np.prod([1-(a+b['h'])/n for a in DEN[b['mu']] if a+b['h'] < DMAX and not b['sum']])
    return r
def bernv(n, n0, n1, d): return bern(n, n0, n1, d)
NS = 22; _i3 = [p for p in itertools.permutations(range(3))]
for _b in ('s', 's2', 'full', 'f2'):
    SPEC[_b+'+3'] = SPEC[_b]; MARKS[_b+'+3'] = [(3, 0, (), _i3)]
    SPEC[_b+'+2'] = SPEC[_b]; MARKS[_b+'+2'] = [(2, 1, (1,), _i3)]
    SPEC[_b+'+23'] = SPEC[_b]; MARKS[_b+'+23'] = [(2, 1, (1,), _i3), (3, 0, (), _i3)]
_w1 = {'a': [(0, 1), (1, 0)], 'b': [(0, 1), (1, 0), (0, 1, 2), (1, 0, 2), (1, 2, 0)], 'c': [w for l in (2, 3) for w in rgs(l, 1) if 0 in w and len(set(w)) >= 2]}
_w1['e'] = [w for w in _w1['c'] if w not in ((0, 1, 1), (1, 1, 0))]; _w1['f'] = [w for w in _w1['c'] if w not in ((0, 0, 1), (1, 0, 0))]; _w1['g'] = [w for w in _w1['c'] if w not in ((0, 1, 0), (1, 0, 1))]; _w1['h'] = [w for w in _w1['c'] if w not in ((0, 1), (1, 0))]; _w1['d'] = [w for w in _w1['c'] if len(set(w)) == 2]
for _b in ('s', 's2', 'full'):
    for _k in _w1: SPEC[_b+'+2'+_k] = SPEC[_b]; MARKS[_b+'+2'+_k] = [(2, 1, (1,), _i3), (1, 1, (1,), _w1[_k])]
    for _k in 'cefgh': SPEC[_b+'+1'+_k] = SPEC[_b]; MARKS[_b+'+1'+_k] = [(1, 1, (1,), _w1[_k])]
    SPEC[_b+'+2A'] = (SPEC['full'][0], SPEC[_b][1]); MARKS[_b+'+2A'] = MARKS[_b+'+2c']
def cheb(n, n0, n1, d): u = (2/n-1/n0-1/n1)/(1/n0-1/n1); return [np.cos(r*np.arccos(np.clip(u, -1, 1))) if abs(u) <= 1 else np.polynomial.chebyshev.chebval(u, [0]*r+[1]) for r in range(d+1)]
NS = 22
def nullspace(P, n0, n1, d, basis=cheb, extra=()):
    ns = [1/((1/n0+1/n1)/2+(1/n0-1/n1)/2*np.cos(np.pi*(2*i+1)/(2*NS))) for i in range(NS)] if d else [n0]
    E, e = [], []
    for n in list(ns)+list(extra): R, b = P.rows(n); R = R*dvec(P, n)[None]; E.append(np.hstack([B*R for B in basis(n, n0, n1, d)])); e.append(b)
    E = np.vstack(E); e = np.concatenate(e); s = np.maximum(np.abs(E).max(1), 1e-300); z = s > 1e-200; E = E[z]/s[z, None]; e = e[z]/s[z]
    U, S, Vt = np.linalg.svd(E, full_matrices=True); k = int((S > 1e-10*S[0]).sum()); x0 = Vt[:k].T@((U[:, :k].T@e)/S[:k]); return x0, Vt[k:].T, np.abs(E@x0-e).max(), S[max(0, k-2):k+2]
def nodesolve(P, n0, n1, d, nodes, x0, Nz, wt=None, tol=1e-9, tl=100., bound=1e3, basis=cheb, skip=lambda b, n: False):
    N = P.N; nz = Nz.shape[1]; nv = nz+1; X0 = x0.reshape(d+1, N); NN = Nz.reshape(d+1, N, nz); A = []; rhs = []; cones = []
    for n in nodes:
        ph = np.array(basis(n, n0, n1, d)); v0 = ph@X0; V = np.einsum('d,dnz->nz', ph, NN)
        for (o, m, st), b in zip(P.off, P.M.blocks):
            if not m or skip(b, n): continue
            tr = np.array([i == j for j in range(m) for i in range(j+1)]); g = np.where(tr, 1., 2**.5); q = m*(m+1)//2; B = np.zeros((q, nv)); B[:, :nz] = -V[o:o+q]*g[:, None]; w = 1. if wt is None else wt(b, n); B[tr, -1] = w; A.append(B); rhs.append(v0[o:o+q]*g); cones.append(clarabel.PSDTriangleConeT(m))
    B = np.zeros((1, nv)); B[0, -1] = 1; A.append(B); rhs.append([1.]); B = np.vstack([np.eye(nz, nv), -np.eye(nz, nv)]); A.append(B); rhs.append(np.full(2*nz, bound)); cones.append(clarabel.NonnegativeConeT(1+2*nz))
    A = np.vstack(A); A[np.abs(A) < 1e-15] = 0; q = np.zeros(nv); q[-1] = -1; st = clarabel.DefaultSettings(); st.verbose = False; st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol; st.max_iter = 200; st.time_limit = tl; st.max_threads = int(os.environ['OMP_NUM_THREADS'])
    o = clarabel.DefaultSolver(sparse.csc_matrix((nv, nv)), q, sparse.csc_matrix(A), np.concatenate(rhs), cones, st).solve(); x = np.array(o.x); return x[-1], x0+Nz@x[:-1], str(o.status)
def mineig(P, x, n, n0, n1, d, basis=cheb):
    v = np.array(basis(n, n0, n1, d))@x.reshape(d+1, P.N); r = []
    for (o, m, st), b in zip(P.off, P.M.blocks):
        A = np.zeros((m, m))
        for j in range(m):
            for i in range(j+1): A[i, j] = A[j, i] = v[o+j*(j+1)//2+i]
        r.append(np.linalg.eigvalsh(A)[0] if m else 1.)
    return r
def nodeset(n0, n1): return sorted({n0, n0+1, n0+2, n0+4, n0+7, (n0+n1)//2, n1-9, n1-4, n1-1, n1})
if __name__ == '__main__':
    n0, n1, d = map(int, sys.argv[1:4]); DMAX = n0; spec = sys.argv[4]; t0 = time.time(); w, dr = SPEC[spec]; a, b = cn37(); P = Prob(Model({f: list(v) for f, v in w.items()}, set(dr), MARKS.get(spec, ())), 6, (0, a/2**17, b/2**17))
    print(P.N, [m for _, m, _ in P.off]) if d == 0 else None
    if len(sys.argv) > 5 and sys.argv[5] == 'bern':
        x0, Nz, res, S = nullspace(P, n0, n1, d, bernv); v = nodesolve(P, 0, d, d, range(d+1), x0, Nz, basis=lambda r, a, b, d: np.eye(d+1)[r]); print(n0, n1, d, spec, 'BERNSTEIN free', Nz.shape[1], 'res %.0e' % res, 't=%.3e' % v[0], v[2], 'max|x| %.1e' % np.abs(v[1]).max(), '%.0fs' % (time.time()-t0)); pickle.dump((P, d, v[1]), open(SCR+r'\nb_%d_%d_%d_%s.pkl' % (n0, n1, d, spec), 'wb')); sys.exit()
    x0, Nz, res, S = nullspace(P, n0, n1, d) if d else nullspace(P, n0, n1, 0, basis=lambda *a: [1.]); v = nodesolve(P, n0, n1, d, nodeset(n0, n1) if d else [n0], x0, Nz) if d else nodesolve(P, n0, n1, d, [n0], x0, Nz, basis=lambda *a: [1.]); ck = {n: min(mineig(P, v[1], n, n0, n1, d, cheb if d else (lambda *a: [1.]))) for n in range(n0, n1+1)}; w = min(ck, key=ck.get)
    print(n0, n1, d, spec, 'free', Nz.shape[1], 'res %.0e' % res, 't=%.3e' % v[0], v[2], 'min over integers %.2e at %d' % (ck[w], w), 'max|x| %.1e' % np.abs(v[1]).max(), '%.0fs' % (time.time()-t0), flush=True)
    pickle.dump((P, d, v[1]), open(SCR+r'\nd_%d_%d_%d_%s.pkl' % (n0, n1, d, spec), 'wb'))
