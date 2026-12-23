"""Bernstein fit on n0..n1 with a degree per block: pair-frame families degree d, indicator families (c = 0, all marked) degree e.
 usage: n0 n1 d e words(s|s2|full) marks   marks: subset of the characters 1,2,3 (indicator families) a (h=2,c=1) b (h=1,c=1)"""
from s31_k2_pos_node import *; import s31_k2_pos_node as N
def ordered(pats, h):                  # all patterns with h marked letters, every mark occurs, shortest first
    out = set()
    for p in pats:
        L = sorted(set(p))
        for t in itertools.permutations(L, h):
            m = {x: i for i, x in enumerate(t)}; d = dict(m); out.add(tuple(d.setdefault(x, len(d)) for x in p))
    return sorted(out, key=lambda p: (len(set(p)), len(p), p))
def marks(ch):
    r = []
    for c in ch:
        if c in '123': r.append((int(c), 0, (), ordered(W3, int(c))))
        if c == 'a': r.append((2, 1, (1,), _i3))
        if c == 'b': r.append((1, 1, (1,), N._w1['c']))
    return r
_i3 = N._i3
ZERO = {('T', (1,), 0), ('S0', (2, 1), 0), ('S0', (1, 1, 1), 0), ('S0', (), 3)}      # blocks that vanish at n = 2
class Uni:
    def __init__(self, n0, n1, d, e, words, mk, ns=None, den=False):
        self.n0, self.n1, self.d, self.e = n0, n1, d, e; words0 = words; words = words.rstrip('M'); w, dr = SPEC[words]; a, b = cn37(); Mo = Model({f: list(v) for f, v in w.items()}, set(dr), marks(mk)); Mo.factor(ZERO if n0 == 2 and n1 > 2 else (), n0); self.P = P = Prob(Mo, 6, (0, a/2**17, b/2**17))
        N.USEDEN = den; N.DMAX = n0; self.deg = [e if b['sum'] and (b['c'] == 0 or 'M' in words0) else d for b in P.M.blocks]; self.deg = [g-1 if b['z'] else g for g, b in zip(self.deg, P.M.blocks)]; self.off = []; o = 0
        for (q, m, st), g in zip(P.off, self.deg): self.off.append(o); o += m*(m+1)//2*(g+1)
        self.nz = o
    def row(self, n):
        P = self.P; R, b = P.rows(n); R = R*dvec(P, n)[None]; X = np.zeros((R.shape[0], self.nz))
        for (q, m, st), g, o in zip(P.off, self.deg, self.off):
            k = m*(m+1)//2
            for r, B in enumerate(bern(n, self.n0, self.n1, g)): X[:, o+r*k:o+(r+1)*k] = B*R[:, q:q+k]
        return X, b
    def solve(self, NS=24, tol=1e-9, tl=100., wt=lambda b, r: 1.):
        n0, n1 = self.n0, self.n1; ns = [1/((1/n0+1/n1)/2+(1/n0-1/n1)/2*np.cos(np.pi*(2*i+1)/(2*NS))) for i in range(NS)]; E, e = zip(*[self.row(n) for n in ns]); E = np.vstack(E); e = np.concatenate(e); s = np.abs(E).max(1); z = s > 1e-200; E = E[z]/s[z, None]; e = e[z]/s[z]
        import scipy.linalg as sl
        G = E.T@E; w, V = np.linalg.eigh(G); V = V[:, ::-1]; w = w[::-1]; k = int((w > 1e-15*w[0]).sum()); Vr = V[:, :k]; Er = Vr.T; er = (Vr.T@(E.T@e))/w[:k]; self.rank = k; self.res = np.abs(E@(Vr@er)-e).max(); nz = self.nz; Nz = V[:, k:]; self.free = nz-k; x0 = Vr@er
        self.gap = (w[k-1]/w[0], w[k]/w[0] if k < nz else 0); f = Nz.shape[1]; A, rhs, cones = [], [], []
        for b, (q, m, st), g, o in zip(self.P.M.blocks, self.P.off, self.deg, self.off):
            if not m: continue
            tr = np.array([i == j for j in range(m) for i in range(j+1)]); sc = np.where(tr, 1., 2**.5); k = m*(m+1)//2
            for r in range(g+1): B = np.zeros((k, f+1)); B[:, :f] = -Nz[o+r*k:o+(r+1)*k]*sc[:, None]; B[tr, -1] = wt(b, r); A.append(B); rhs.append(x0[o+r*k:o+(r+1)*k]*sc); cones.append(clarabel.PSDTriangleConeT(m))
        B = np.zeros((1, f+1)); B[0, -1] = 1; A.append(B); rhs.append([1.]); A.append(np.vstack([np.eye(f, f+1), -np.eye(f, f+1)])); rhs.append(np.full(2*f, 1e3)); cones.append(clarabel.NonnegativeConeT(1+2*f)); A = np.vstack(A); A[np.abs(A) < 1e-14] = 0
        q = np.zeros(f+1); q[-1] = -1; st = clarabel.DefaultSettings(); st.verbose = False; st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol; st.max_iter = 200; st.time_limit = tl; st.max_threads = int(os.environ['OMP_NUM_THREADS'])
        s = clarabel.DefaultSolver(sparse.csc_matrix((f+1, f+1)), q, sparse.csc_matrix(A), np.concatenate(rhs), cones, st).solve(); x = np.array(s.x); self.x = x0+Nz@x[:f]; self.t = x[-1]; self.status = str(s.status); return self
    def mats(self):
        for b, (q, m, st), g, o in zip(self.P.M.blocks, self.P.off, self.deg, self.off):
            k = m*(m+1)//2
            for r in range(g+1):
                A = np.zeros((m, m)); v = self.x[o+r*k:o+(r+1)*k]
                for j in range(m):
                    for i in range(j+1): A[i, j] = A[j, i] = v[j*(j+1)//2+i]
                yield b, r, A
if __name__ == '__main__':
    n0, n1, d, e = map(int, sys.argv[1:5]); t0 = time.time(); U = Uni(n0, n1, d, e, sys.argv[5], sys.argv[6] if len(sys.argv) > 6 and sys.argv[6] != '-' else '', den='den' in sys.argv).solve(); sing = {}
    for b, r, A in U.mats():
        w = np.linalg.eigvalsh(A); k = int((w < 1e-8).sum())
        if k: sing[b['f'], b['mu'], b['h'], r] = k
    print(' '.join(sys.argv[1:]), [m for _, m, _ in U.P.off], 'unk', U.nz, 'rank', U.rank, 'gap %.0e/%.0e' % U.gap, 'res %.0e' % U.res, 't=%.3e' % U.t, U.status, 'max %.1e' % np.abs(U.x).max(), 'sing', sing if len(sing) < 8 else len(sing), '%.0fs' % (time.time()-t0), flush=True)
    pickle.dump(U, open(SCR+r'\uni_%s.pkl' % '_'.join(sys.argv[1:]), 'wb'))
