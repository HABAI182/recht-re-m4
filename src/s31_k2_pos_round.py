"""Centring (path following on exact affine space) and exact rounding of a Cert.   usage: tag n1 prune-state|drops p,p,.. [log]"""
from s31_k2_pos_cert import *; import json
class Rounder:
    def __init__(self, C):
        self.C = C; piv, left = eliminate([(r, b) for r, b, _, _ in C.rows]); piv2, left2 = eliminate(list(left.values()), allow=True); assert not left2; self.piv = piv+piv2; self.nodd = len(piv2); self.pv = {v for v, _, _ in self.piv}
    def exact(self, z, p):
        """free variables rounded to multiples of 2^-p, pivots solved exactly"""
        n = len(z); q = [None if v in self.pv else Fr(round(z[v]*2**p), 2**p) for v in range(n)]
        for v, r, b in reversed(self.piv): q[v] = b-sum(x*q[u] for u, x in r.items() if u != v)
        assert all(sum(c*q[v] for v, c in r.items()) == b for r, b, _, _ in self.C.rows); return q
    def bern(self, q):
        """exact Bernstein matrices B_(F,r):  (n1-n0)^g n^g m(1/n) = sum_r (n1-n)^(g-r) (n-n0)^r B_r   (binomials included in B)"""
        C = self.C; out = []; n0, n1 = C.n0, C.n1
        for Q, (B, m, s, g) in enumerate(C.blk):
            T = [pmul(ppow((n0, n1), g-t), ppow((1, 1), t)) for t in range(g+1)]; A = [[[None]*m for _ in range(m)] for _ in range(g+1)]
            for j in range(m):
                for i in range(j+1):
                    c = [q[C.vix[Q, i+s, j+s, t]] for t in range(g+1)]
                    for r in range(g+1): A[r][i][j] = A[r][j][i] = sum(c[t]*T[t][r] for t in range(g+1)) if g else c[0]
            out.append(A)
        return out
    def to_float(self, q):
        C = self.C; x = np.zeros(C.nz)
        for (B, m, s, g), bl, o in zip(C.blk, self.bern(q), C.off):
            k = m*(m+1)//2; sc = C.cab[2] if B['f'] == 'P' else 1
            for r in range(g+1): f = Fr(sc, comb(g, r)*C.n0**(g-r)*C.n1**r); x[o+r*k:o+(r+1)*k] = [float(bl[r][i][j]*f) for j in range(m) for i in range(j+1)]
        return x
def center(C, R, wall=45., log=False, x=None, tau0=None):
    E = C.E.toarray(); x = C.x if x is None else x; x = R.to_float(R.exact(C.B@x, 60)); print('exact base: residual %.1e' % np.abs(E@x-C.eq).max(), 'pivots', len(R.piv), 'odd', R.nodd, flush=True)
    _, s_, vt = np.linalg.svd(E, full_matrices=True); rk = int((s_ > 1e-10*s_[0]).sum()); assert rk == len(R.piv), (rk, len(R.piv)); Nn = vt[rk:].T; f = Nn.shape[1]; bl = []
    for q, ((B, m, st_, g), o) in enumerate(zip(C.blk, C.off)):
        k = m*(m+1)//2
        for r in range(g+1):              # on a face: the principal submatrix without the first index of every kernel vector
            ix = [i for i in range(m) if i+st_ not in {min(v) for v in C.fidx.get((q, r), ())}]
            if ix: I = np.array([[max(i, j)*(max(i, j)+1)//2+min(i, j) for j in ix] for i in ix]); bl.append((o+r*k, len(ix), I, Nn[o+r*k:o+(r+1)*k][I.ravel()].reshape(len(ix), len(ix), f), k))
    y = np.zeros(f); t0 = time.time()
    def mats(y): z = x+Nn@y; return [z[o:o+k][I] for o, m, I, D, k in bl]
    def phi(y, s):
        v = 0
        for A in mats(y):
            try: v -= 2*np.log(np.diag(np.linalg.cholesky(A+s*np.eye(len(A))))).sum()
            except np.linalg.LinAlgError: return np.inf
        return v
    def newton(y, s, tau, var):
        Ws, Is = [], []
        for A, (o, m, I, D, _) in zip(mats(y), bl):
            L = np.linalg.cholesky(A+s*np.eye(m)); Li = sl.solve_triangular(L, np.eye(m), lower=True); W = np.einsum('ia,abf->ibf', Li, D, optimize=True); W = np.einsum('ibf,jb->ijf', W, Li, optimize=True); iu = np.triu_indices(m); sc = np.where(iu[0] == iu[1], 1., 2**.5); Ws.append(np.column_stack([W[iu], (Li@Li.T)[iu]] if var else [W[iu]])*sc[:, None]); Is.append(np.eye(m)[iu])
        W = np.vstack(Ws); I_ = np.concatenate(Is); F = W.shape[1]; d = np.sqrt((W*W).sum(0)); d[d == 0] = 1; Q = np.linalg.qr(np.vstack([W/d, 1e-10*np.eye(F)]), mode='r'); g = W.T@I_
        if var: g[-1] -= tau
        step = sl.solve_triangular(Q, sl.solve_triangular(Q, g/d, trans='T'))/d; dec = g@step; ds = step[-1] if var else 0.; dy = step[:f]; a = 1.; p0 = tau*s*var+phi(y, s)
        while a > 1e-7 and not tau*(s+a*ds)*var+phi(y+a*dy, s+a*ds) <= p0+1e-10*abs(p0): a /= 2
        return (y+a*dy, s+a*ds, dec, a) if a > 1e-7 else (y, s, dec, 0.)
    lo = min(np.linalg.eigvalsh(A)[0] for A in mats(y)); s = 2*max(0, -lo)+1e-7; nm = sum(b[1] for b in bl); tau = tau0 or 3e6; it = 0; ph = 1
    while time.time()-t0 < wall:
        y, s, dec, a = newton(y, s, tau, ph == 1); it += 1
        if log: print(it, 'phase', ph, 's %.2e' % s, 'tau %.0e' % tau, 'dec %.1e' % dec, 'a %.2g' % a, '%.0fs' % (time.time()-t0), flush=True)
        if ph == 1:
            if s < 0: ph = 2; s = 0.; tau = 0; continue
            if dec < 1 or a == 0:
                if nm/tau < s/20: print('phase I: optimal s about %.2e, infeasible' % (s-nm/tau), flush=True); break
                tau *= 4
        elif dec < .1 or a == 0: break
    mn = min(np.linalg.eigvalsh(A)[0] for A in mats(y)); return x+Nn@y, mn, it
def check(C, R, q):
    bad = [(B['f']+'*'*(B['sum']*B['h']), st(B['mu']), r) for Q, ((B, m, s, g), bl) in enumerate(zip(C.blk, R.bern(q))) for r, A in enumerate(bl) if m and not (lambda v: v[0] and v[1] == len(C.fidx.get((Q, r), ())))(ldl_ok(A))]; den = 1
    for v in q: den = lcm(den, v.denominator)
    return bad, den, max(abs(int(v*den)).bit_length() for v in q)
FACE_U = [('S0', (1,), 1, 0, {((1, 1, 0), (0,)): 2, ((1, 2, 0), (0,)): -1}), ('S0', (1,), 1, 0, {((0, 1, 2), (2,)): 1}), ('Ak', (1,), 0, 0, {((0, 1), (1,)): 2, ((1, 2), (1,)): -1})]
def drops(a): return json.load(open(SCR+r'\prune_%s.json' % a))['drop'] if a[0] not in '-SMATPD' or len(a) < 3 else [x for x in a.split('+') if x and x != '-']
if __name__ == '__main__':
    t0 = time.time(); tag, n1 = sys.argv[1], int(sys.argv[2]); dr = drops(sys.argv[3]); C = Cert(n1, dr, faces=FACE_U if 'face' in sys.argv else ()).solve(); print(C.U.sizes(), 'cab', C.cab, 'S', C.S, 'unk', C.nz, 'rows', len(C.rows), 't %.2e' % C.t, C.status, '%.0fs' % (time.time()-t0), flush=True)
    R = Rounder(C); print('elimination %.0fs' % (time.time()-t0), flush=True); x, mn, it = center(C, R, log='log' in sys.argv); print('centre min eig %.2e, %d iterations, %.0fs' % (mn, it, time.time()-t0), flush=True)
    for p in map(int, sys.argv[4].split(',')):
        q = R.exact(C.B@x, p); bad, den, bits = check(C, R, q); print('p', p, 'den 2^%d*%d' % (v2(den), den >> v2(den)), 'bits', bits, 'not PD', len(bad), bad[:4], '%.0fs' % (time.time()-t0), flush=True)
        if not bad: pickle.dump(dict(n1=n1, drop=dr, cab=C.cab, p=p, q=q, x=x), open(SCR+r'\cert_%s.pkl' % tag, 'wb')); break
