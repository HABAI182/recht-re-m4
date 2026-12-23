"""Exact linear system in the power basis: M_F[i,j](n) = sum_k m_(F,i,j,k) n^(S+e_F-l_i-l_j-k), Q = n^S.  Elimination with dyadic unit pivots only.
 usage: d e words marks"""
from s31_k2_pos_mom import *; from math import gcd, lcm
def cchoice(n0=2, n1=37, tol=2e-4):
    """smallest k with integers a, b:  c(n) = (a+b n)/k,  c(n)^2 >= (sqrt n+1)/2 on n0..n1, c(n1) within tol of the bound"""
    need = lambda n: ((n**.5+1)/2)**.5
    for k in range(20, 3000):
        for b in range(int(.0105*k), int(.0116*k)+2):
            a = max(int(np.ceil(need(n)*k-b*n-1e-12)) for n in range(n0, n1+1))
            if (a+b*n1)/k-need(n1) < tol and all(2*(a+b*n)**2 >= k*k and (2*(a+b*n)**2-k*k)**2 >= n*k**4 for n in range(n0, n1+1)): return a, b, k
class Exact:
    def __init__(self, d, e, words, mk, cab=None, n0=2, n1=37):
        self.cab = cab or cchoice(n0, n1); a, b, k = self.cab; self.U = U = Mom(n0, n1, d, e, words, mk); U.P = Prob(U.P.M, 6, (0, a/k, b/k)); P = U.P; M = P.M; self.M = M
        self.S = S = max(g+2*max(B['l'])-B['e'] for g, B in zip(U.deg, M.blocks)); self.ws = P.ws; self.co = [M.coef(w, (0, a, b), k) for w in P.ws]       # X_P = (a+bn)n - k P, unknown M_P/k
        self.vix = {}; self.cols = []
        for q, (B, (o, m, st), g) in enumerate(zip(M.blocks, P.off, U.deg)):
            for j in range(st, st+m):
                for i in range(st, j+1):
                    for t in range(g+1): self.vix[q, i, j, t] = len(self.cols); self.cols.append((q, i, j, t))
        self.rows = []
        for w, co in zip(self.ws, self.co):
            eq = {}                     # power of n -> {var: int}
            def put(q, i, j, p):
                i, j = min(i, j), max(i, j); B = M.blocks[q]; s = S+B['e']-B['l'][i]-B['l'][j]
                for t in range(U.deg[q]+1):
                    for x, c in enumerate(p):
                        if c: d_ = eq.setdefault(s-t+x, {}); v = self.vix[q, i, j, t]; d_[v] = d_.get(v, 0)+c
            for (q, i, j), p in co.items():
                B = M.blocks[q]
                if not B['ker'] or i > 0: put(q, i, j, p); continue
                y = [ffact(-B['h'], f) for f in B['fr']]; m = len(y)
                if j > 0:
                    for r in range(1, m): put(q, r, j, pscale(pmul(p, y[r]), -1))
                else:
                    for r in range(1, m):
                        for u in range(1, m): put(q, r, u, pmul(p, pmul(y[r], y[u])))
            tg = pmul((0,)*S+(1,), target(w)) if target(w) else ()
            for x in set(eq)|{i for i, c in enumerate(tg) if c}:
                r = {v: c for v, c in eq.get(x, {}).items() if c}; b_ = tg[x] if x < len(tg) else 0
                if r or b_: self.rows.append((r, b_, w, x))
def v2(x): return (x & -x).bit_length()-1
def eliminate(rows, prefer=None, allow=False):
    """rows: list of (dict, rhs) with Fractions/ints; pivots odd part 1.  returns pivot list [(var, coef, row)] in elimination order and the leftover rows"""
    R = {i: dict(r) for i, (r, b) in enumerate(rows)}; B = {i: Fr(b) for i, (r, b) in enumerate(rows)}; C = {}
    for i, r in R.items():
        for v in r: C.setdefault(v, set()).add(i)
    piv = []; left = []; import heapq; H = [(len(r), i) for i, r in R.items()]; heapq.heapify(H); stuck = {}
    while H:
        l, i = heapq.heappop(H)
        if i not in R or len(R[i]) != l: continue
        r = R[i]
        if not r:
            if B[i]: raise ValueError('inconsistent %s' % B[i])
            del R[i]; continue
        c0 = [Fr(c) for c in r.values()]; dn = 1
        for c in c0: dn = dn*c.denominator//gcd(dn, c.denominator)
        g = 0
        for c in c0: g = gcd(g, int(c*dn))
        g >>= v2(g)
        if g > 1:
            for v in r: r[v] = Fr(r[v])/g
            B[i] /= g
        best = None
        for v, c in r.items():
            c = Fr(c); o = abs(c.numerator)
            if (c.denominator & (c.denominator-1)) == 0 and (o & (o-1)) == 0:
                s = (len(C[v]), 0 if prefer is None else prefer(v)); best = min(best, (s, v)) if best else (s, v)
        if best is None:
            if not allow: stuck[i] = l; continue
            best = min(((abs(Fr(c).numerator)>>v2(abs(Fr(c).numerator)), len(C[v])), v) for v, c in r.items())
        v = best[1]; c = Fr(r[v]); row = {u: x/c for u, x in r.items()}; rb = B[i]/c; piv.append((v, row, rb)); del R[i]
        for u in r: C[u].discard(i)
        for k in list(C[v]):
            q = R[k]; f = q[v]
            for u, x in row.items():
                y = q.get(u, 0)-f*x
                if y == 0:
                    if u in q: del q[u]; C[u].discard(k)
                else:
                    q[u] = y; C[u].add(k)
            B[k] -= f*rb; heapq.heappush(H, (len(q), k)); stuck.pop(k, None)
    return piv, {i: (R[i], B[i]) for i in R if R[i] or B[i]}
def solve_exact(X, z, p, piv=None):
    """z: float solution in the power basis; free variables rounded to 2^-p, the others solved exactly (back substitution)"""
    if piv is None: piv, left = eliminate([(r, b) for r, b, _, _ in X.rows]); piv2, left2 = eliminate(list(left.values()), allow=True); assert not left2; piv = piv+piv2; X.nodd = len(piv2)
    pv = {v for v, _, _ in piv}; q = [None if v in pv else Fr(round(z[v]*2**p), 2**p) for v in range(len(z))]
    for v, r, b in reversed(piv): q[v] = b-sum(x*q[u] for u, x in r.items() if u != v)
    assert all(sum(c*q[v] for v, c in r.items()) == b for r, b, _, _ in X.rows); return q, piv
def to_bern(X, q, n0=2, n1=37):
    """Bernstein matrices A_(F,r):  n^g m(1/n) = sum_r C(g,r) (n1-n)^(g-r) (n-n0)^r A_r"""
    out = []
    for Q, (B, (o, m, st), g) in enumerate(zip(X.M.blocks, X.U.P.off, X.U.deg)):
        # p(n) = sum_t m_t n^(g-t); substitute n = (n0 a + n1 b)/(n1-n0), a = n1-n, b = n-n0  (a+b = n1-n0)
        T = []
        for t in range(g+1):
            x = pmul(ppow((n0, n1), g-t), ppow((1, 1), t)); T.append([Fr(x[r], comb(g, r)*(n1-n0)**g) for r in range(g+1)])        # polynomial in b/a
        A = [[[None]*m for _ in range(m)] for _ in range(g+1)]
        for j in range(m):
            for i in range(j+1):
                c = [q[X.vix[Q, i+st, j+st, t]] for t in range(g+1)]
                for r in range(g+1): A[r][i][j] = A[r][j][i] = sum(c[t]*T[t][r] for t in range(g+1))
        out.append(A)
    return out
def power_basis(X, x, n0=2, n1=37):
    """float solution of the Bernstein fit -> power coefficients m_t  (P family divided by k)"""
    U = X.U; z = np.zeros(len(X.cols))
    for Q, (B, (o, m, st), g, off) in enumerate(zip(X.M.blocks, U.P.off, U.deg, U.off)):
        T = np.zeros((g+1, g+1))                                        # m(u) = sum_r C(g,r) la^(g-r) (1-la)^r a_r,  la = (u-1/n1)/(1/n0-1/n1), as polynomial in u
        h = 1/(1/n0-1/n1); la = np.array([-h/n1, h]); mu = np.array([1+h/n1, -h])
        for r in range(g+1):
            p = np.array([1.])
            for _ in range(g-r): p = np.convolve(p, la)
            for _ in range(r): p = np.convolve(p, mu)
            T[:, r] = comb(g, r)*p
        k = m*(m+1)//2; a = x[off:off+k*(g+1)].reshape(g+1, k); c = T@a/(X.cab[2] if B['f'] == 'P' else 1)
        for j in range(m):
            for i in range(j+1):
                for t in range(g+1): z[X.vix[Q, i+st, j+st, t]] = c[t, j*(j+1)//2+i]
    return z
def ldl_ok(A):
    """exact: positive semidefinite, by elimination (a zero pivot needs a zero row)"""
    A = [r[:] for r in A]; n = len(A); z = 0
    for c in range(n):
        d = A[c][c]
        if d < 0: return False, z
        if d == 0:
            if any(A[c][j] for j in range(c, n)): return False, z
            z += 1; continue
        for i in range(c+1, n):
            if A[i][c]:
                f = A[i][c]/d
                for j in range(c, n): A[i][j] -= f*A[c][j]
    return True, z
if __name__ == '__main__':
    t0 = time.time(); X = Exact(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]); ps = list(map(int, sys.argv[5].split(',')))
    print('c', X.cab, 'S', X.S, 'vars', len(X.cols), 'rows', len(X.rows), '%.0fs' % (time.time()-t0), flush=True); U = X.U; U.solve(); print('t %.3e' % U.t, U.status, 'res %.0e' % U.res, '%.0fs' % (time.time()-t0), flush=True)
    G = U.E@U.E.T; w, V = np.linalg.eigh(G); k = w > 1e-13*w[-1]
    for _ in range(3): U.x -= U.E.T@(V[:, k]@((V[:, k].T@(U.E@U.x-U.eq))/w[k]))
    me = [(np.linalg.eigvalsh(A)[0], B['f'], B['mu'], B['h'], r) for B, r, A in U.mats()]; print('after projection res %.0e' % np.abs(U.E@U.x-U.eq).max(), 'min eig', sorted(me)[:6], flush=True)
    z = power_basis(X, U.x); piv = None
    for p in ps:
        q, piv = solve_exact(X, z, p, piv); A = to_bern(X, q); dev = max(abs(float(q[i])-z[i]) for i in range(len(z))); bad = []; zer = 0
        for B, bl in zip(X.M.blocks, A):
            for r, C in enumerate(bl): ok, zz = ldl_ok(C); zer += zz; bad += [] if ok else [(B['f'], B['mu'], B['h'], r)]
        den = 1
        for v in q: den = lcm(den, v.denominator)
        odd = den >> v2(den); print('p', p, 'odd pivots', X.nodd, 'deviation %.1e' % dev, 'denominator 2^%d*%d' % (v2(den), odd), 'bits', max(abs(int(v*den)).bit_length() for v in q), 'not PSD', bad[:8], len(bad), 'zero pivots', zer, '%.0fs' % (time.time()-t0), flush=True)
        if not bad: pickle.dump((sys.argv[1:], p, q), open(SCR+r'\ex_%s.pkl' % '_'.join(sys.argv[1:5]), 'wb')); break
