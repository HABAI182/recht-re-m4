"""Exact equations, solver, centring and exact rounding for both regimes (n0 = 2, n1 = 37, degree d; and the point n0 = n1 = 38, degree 0).
   M_F[i,j](n) = [n - n0] sum_t m_(F,i,j,t) n^(S+e_F-l_i-l_j-t),  Q = n^S.   X_P = (a + b n) n - k P  with integers a, b, k."""
from s31_k2_pos_gen import *; from s31_k2_pos_exact import eliminate, solve_exact, ldl_ok, v2; from math import gcd, lcm; import scipy.linalg as sl
def rat_above(x, tol):                 # fraction with the smallest denominator in [x, x+tol]
    for k in range(1, 10**7):
        a = int(np.ceil(x*k-1e-13*k))
        while (2*a*a-k*k) < 0 or (2*a*a-k*k)**2 < 38*k**4: a += 1
        if a/k <= x+tol: return a, 0, k
class Cert:
    def __init__(self, n1, drop, d=4, zero=None, cab=None, conf=None, n0=2, cz=(), faces=()):
        self.faces = faces                # [(family, shape, marks, r, {(word, positions): int})]: exact kernel vectors of the Bernstein matrix number r
        point = n1 == n0 or n1 == 38; self.n0, self.n1 = (n1, n1) if point else (n0, n1); self.point = point; self.cab = a, b, k = cab or ((388, 0, 205) if point else (202, 1, 127))
        cf = conf or (conf38(drop) if point else conf37(drop)); self.U = U = Gen(self.n0, self.n1, 0 if point else d, cf, (0, a/k, b/k), 8 if point else 6, (zero if zero is not None else ZERO0 if n0 == 2 else ()) if not point else ())
        self.M = M = U.P.M; self.blk = [(B, m, st_, g) for B, (_, m, st_), g in zip(M.blocks, U.P.off, U.deg)]; self.ws = U.P.ws; self.off = U.off; self.nz = U.nz
        self.S = S = max(g+2*max(B['l'])-B['e'] for B, m, st_, g in self.blk if m); self.co = [M.coef(w, (0, a, b), k) for w in self.ws]; self.build()
    def build(self):
        self.vix = {}; self.nv = 0
        for q, (B, m, s, g) in enumerate(self.blk):
            for j in range(s, s+m):
                for i in range(s, j+1):
                    for t in range(g+1): self.vix[q, i, j, t] = self.nv; self.nv += 1
        self.rows = []; S = self.S
        for w, co in zip(self.ws, self.co):
            eq = {}
            def put(q, i, j, p):
                i, j = min(i, j), max(i, j); B = self.blk[q][0]; s = S+B['e']-B['l'][i]-B['l'][j]
                for t in range(self.blk[q][3]+1):
                    v = self.vix[q, i, j, t]
                    for x, c in enumerate(p):
                        if c: d_ = eq.setdefault(s-t+x, {}); d_[v] = d_.get(v, 0)+c
            for (q, i, j), p in co.items():
                B = self.blk[q][0]
                if not B['ker'] or i > 0: put(q, i, j, p); continue
                y = [ffact(-B['h'], f) for f in B['fr']]; m = len(y)
                if j > 0:
                    for r in range(1, m): put(q, r, j, pscale(pmul(p, y[r]), -1))
                else:
                    for r in range(1, m):
                        for u in range(1, m): put(q, r, u, pmul(p, pmul(y[r], y[u])))
            tg = pmul((0,)*S+(1,), target(w)) if target(w) else ()
            if self.point:
                r, b, n = {}, pev(tg, self.n0), self.n0
                for x, d_ in eq.items():
                    for v, c in d_.items(): r[v] = r.get(v, 0)+c*n**x
                r = {v: c for v, c in r.items() if c}; g = b
                for c in r.values(): g = gcd(g, c)
                if g: self.rows.append(({v: c//g for v, c in r.items()}, b//g, w, 0))
                continue
            for x in set(eq)|{i for i, c in enumerate(tg) if c}:
                r = {v: c for v, c in eq.get(x, {}).items() if c}; b = tg[x] if x < len(tg) else 0
                if r or b: self.rows.append((r, b, w, x))
        self.fidx = {}
        for f, mu, h, r, v in self.faces:
            q = next(q for q, (B, m, _, _) in enumerate(self.blk) if m and (B['f'], B['mu'], B['h'] if B['sum'] else 0) == (f, mu, h)); B, m, s_, g = self.blk[q]; ix = {(p, a[0][1]): i for i, (p, a) in enumerate(B['F'])}; v = {ix[k]: c for k, c in v.items()}; self.fidx.setdefault((q, r), []).append(v)
            T = [pmul(ppow((self.n0, self.n1), g-t), ppow((1, 1), t))[r] for t in range(g+1)] if g else [1]
            for i in range(s_, s_+m):
                e = {}
                for j, c in v.items():
                    for t in range(g+1):
                        if T[t]: k = self.vix[q, min(i, j), max(i, j), t]; e[k] = e.get(k, 0)+c*T[t]
                self.rows.append((e, 0, None, 0))
        # Bernstein -> power map as sparse matrix, x-layout as in Gen
        I, J, V = [], [], []; n0, n1 = self.n0, self.n1
        for q, ((B, m, s, g), off) in enumerate(zip(self.blk, self.off)):
            T = np.ones((1, 1)) if g == 0 else np.zeros((g+1, g+1))
            if g:
                h = 1/(1/n0-1/n1); la = np.array([-h/n1, h]); mu = np.array([1+h/n1, -h])
                for r in range(g+1):
                    p = np.array([1.])
                    for _ in range(g-r): p = np.convolve(p, la)
                    for _ in range(r): p = np.convolve(p, mu)
                    T[:, r] = comb(g, r)*p
            K = m*(m+1)//2; sc = 1/self.cab[2] if B['f'] == 'P' else 1.
            for j in range(m):
                for i in range(j+1):
                    for t in range(g+1):
                        for r in range(g+1): I.append(self.vix[q, i+s, j+s, t]); J.append(off+r*K+j*(j+1)//2+i); V.append(T[t, r]*sc)
        self.B = sparse.csr_matrix((V, (I, J)), shape=(self.nv, self.nz)); I, J, V = [], [], []
        for y, (r, b, _, _) in enumerate(self.rows):
            m = float(max([abs(c) for c in r.values()]+[abs(b)]))
            for v, c in r.items(): I.append(y); J.append(v); V.append(c/m)
            self.rows[y] = (r, b, _, m)
        E = (sparse.csr_matrix((V, (I, J)), shape=(len(self.rows), self.nv))@self.B).tocsr(); e = np.array([b/m for _, b, _, m in self.rows]); s = np.asarray(abs(E).max(1).todense()).ravel(); s[s == 0] = 1; self.E = sparse.diags(1/s)@E; self.eq = e/s
    def solve(self, tol=1e-9, tl=60., wt=None):
        """max t: all Bernstein matrices >= t"""
        E = self.E.tocsc(); ny = len(self.eq); rows, cols, vals = [], [], []; r0 = 1; cones = [clarabel.ZeroConeT(1)]; tr = np.zeros(ny); blk = []
        for (B, m, s_, g), o in zip(self.blk, self.off):
            if not m: continue
            k = m*(m+1)//2; dg = np.array([i == j for j in range(m) for i in range(j+1)]); f = np.where(dg, 1., 2**-.5)
            for r in range(g+1):
                S = E[:, o+r*k:o+(r+1)*k].tocoo(); w = 1. if wt is None else wt(B, r); tr += w*np.asarray(E[:, o+r*k:o+(r+1)*k][:, np.nonzero(dg)[0]].sum(1)).ravel(); rows += list(r0+S.col); cols += list(S.row); vals += list(-S.data*f[S.col]); blk.append((o+r*k, k, f, r0, dg, w)); r0 += k; cones.append(clarabel.PSDTriangleConeT(m))
        s = np.zeros(ny); np.maximum.at(s, cols, np.abs(vals)); s = 1/np.maximum(s, 1e-12); vals = np.array(vals)*s[cols]
        A = sparse.vstack([sparse.csc_matrix(tr*s), sparse.csc_matrix((vals, (np.array(rows)-1, cols)), shape=(r0-1, ny))]).tocsc(); rhs = np.zeros(r0); rhs[0] = 1; q = self.eq*s; f = np.abs(q).max()
        st_ = clarabel.DefaultSettings(); st_.verbose = False; st_.tol_gap_abs = st_.tol_gap_rel = st_.tol_feas = tol; st_.max_iter = 200; st_.time_limit = tl; st_.max_threads = int(os.environ['OMP_NUM_THREADS'])
        o_ = clarabel.DefaultSolver(sparse.csc_matrix((ny, ny)), q/f, A, rhs, cones, st_).solve(); z = np.array(o_.z)*f; self.t = o_.obj_val*f; self.status = str(o_.status); x = np.zeros(self.nz)
        for o, k, g, r, dg, w in blk: x[o:o+k] = z[r:r+k]*g+dg*self.t*w
        self.x = x; self.res = np.abs(self.E@x-self.eq).max(); return self
    def mats(self, x=None):
        x = self.x if x is None else x
        for (B, m, s_, g), o in zip(self.blk, self.off):
            k = m*(m+1)//2
            for r in range(g+1):
                A = np.zeros((m, m)); iu = np.triu_indices(m); v = x[o+r*k:o+(r+1)*k]; j, i = np.tril_indices(m); A[i, j] = v; A[j, i] = v; yield B, r, A
if __name__ == '__main__':
    t0 = time.time(); a = dict(x.split('=') for x in sys.argv[3:]); drop = [x for x in sys.argv[2].split('+') if x and x != '-']; C = Cert(int(sys.argv[1]), drop, d=int(a.get('d', 4)), n0=int(a.get('n0', 2)), zero=() if 'z' in a and a['z'] == '-' else None, cab=rat_above(((38**.5+1)/2)**.5, float(a['c'])) if 'c' in a else None).solve(float(a.get('tol', 1e-9)))
    low = sorted((np.linalg.eigvalsh(A)[0], B['f']+('*' if B['sum'] else ''), st(B['mu']), r) for B, r, A in C.mats() if len(A)); print(' '.join(sys.argv[1:]), C.U.sizes(), 'cost', C.U.cost(), 'unk', C.nz, 'eq', len(C.eq), 'cab', C.cab, 'res %.0e' % C.res, 't=%.3e' % C.t, C.status, 'low', [('%.0e' % x[0],)+x[1:] for x in low[:3]], '%.0fs' % (time.time()-t0), flush=True)
