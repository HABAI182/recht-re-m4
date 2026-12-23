"""Same fit as s31_k2_pos_uni, solved on the moment side with sparse data:  min b.y, Y_(F,r)(y) >= 0, sum tr = 1;  the multipliers are the matrices A_(F,r).
 One moment per word and per Chebyshev coefficient (in 1/n) of its equation.   usage: as s31_k2_pos_uni"""
from s31_k2_pos_uni import *
class Mom(Uni):
    def solve(self, NS=24, tol=1e-9, tl=100., wt=lambda b, r: 1.):
        n0, n1 = self.n0, self.n1; th = np.pi*(2*np.arange(NS)+1)/(2*NS); ns = 1/((1/n0+1/n1)/2+(1/n0-1/n1)/2*np.cos(th))
        R, B = zip(*[self.row(n) for n in ns]); R = np.array(R); B = np.array(B); C = np.cos(np.outer(np.arange(NS), th))*2/NS; C[0] /= 2       # DCT
        E = np.einsum('kn,nwz->kwz', C, R); e = C@B; sc = np.abs(R).max((0, 2)); sc[sc == 0] = 1; E = (E/sc[None, :, None]).reshape(-1, self.nz); e = (e/sc[None]).ravel(); keep = np.abs(E).max(1) > 1e-11
        self.drop = np.abs(e[~keep]).max() if (~keep).any() else 0; E = E[keep]; e = e[keep]; E[np.abs(E) < 1e-13] = 0; self.E, self.eq = E, e; ny = len(e); self.ny = ny
        rows, cols, vals = [], [], []; r0 = 1; cones = [clarabel.ZeroConeT(1)]; tr = np.zeros(ny); Es = sparse.csc_matrix(E)
        blk = []
        for b, (q, m, st), g, o in zip(self.P.M.blocks, self.P.off, self.deg, self.off):
            if not m: continue
            k = m*(m+1)//2; dg = np.array([i == j for j in range(m) for i in range(j+1)]); f = np.where(dg, 1., .5)      # symmetric matrix entry of the functional
            for r in range(g+1):
                S = Es[:, o+r*k:o+(r+1)*k].tocoo(); w = wt(b, r); tr += w*np.asarray(Es[:, o+r*k:o+(r+1)*k][:, np.nonzero(dg)[0]].sum(1)).ravel()
                rows += list(r0+S.col); cols += list(S.row); vals += list(-S.data*f[S.col]*np.where(dg, 1., 2**.5)[S.col]); blk.append((o+r*k, k, np.where(dg, 1., 2**-.5), r0)); r0 += k; cones.append(clarabel.PSDTriangleConeT(m))
        s = np.zeros(ny); np.maximum.at(s, cols, np.abs(vals)); s = 1/np.maximum(s, 1e-12); vals = np.array(vals)*s[cols]
        A = sparse.vstack([sparse.csc_matrix(tr*s), sparse.csc_matrix((vals, (np.array(rows)-1, cols)), shape=(r0-1, ny))]).tocsc(); rhs = np.zeros(r0); rhs[0] = 1; q = e*s; f = np.abs(q).max()
        st = clarabel.DefaultSettings(); st.verbose = False; st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol; st.max_iter = 200; st.time_limit = tl; st.max_threads = int(os.environ['OMP_NUM_THREADS'])
        s_ = clarabel.DefaultSolver(sparse.csc_matrix((ny, ny)), q/f, A, rhs, cones, st).solve(); z = np.array(s_.z)*f; self.t = s_.obj_val*f; self.status = str(s_.status); x = np.zeros(self.nz)
        for o, k, g, r in blk: x[o:o+k] = z[r:r+k]*g
        for (q, m, st), g, o in zip(self.P.off, self.deg, self.off):          # multipliers are M - t
            for r in range(g+1):
                for j in range(m): x[o+r*(m*(m+1)//2)+j*(j+1)//2+j] += self.t
        self.x = x; self.res = np.abs(E@x-e).max(); return self
if __name__ == '__main__':
    n0, n1, d, e = map(int, sys.argv[1:5]); t0 = time.time(); U = Mom(n0, n1, d, e, sys.argv[5], sys.argv[6] if len(sys.argv) > 6 and sys.argv[6] != '-' else '', den='den' in sys.argv); U.solve(NS=1 if d == e == 0 else 24); sing = {}
    for b, r, A in U.mats():
        w = np.linalg.eigvalsh(A); k = int((w < 1e-8).sum())
        if k: sing[b['f'], b['mu'], b['h'], r] = k
    print(' '.join(sys.argv[1:]), [m for _, m, _ in U.P.off], 'unk', U.nz, 'eq', U.ny, 'res %.0e' % U.res, 't=%.3e' % U.t, U.status, 'max %.1e' % np.abs(U.x).max(), 'sing', sing if len(sing) < 8 else len(sing), '%.0fs' % (time.time()-t0), flush=True)
    U.E = None; pickle.dump(U, open(SCR+r'\mom_%s.pkl' % '_'.join(sys.argv[1:]), 'wb'))
