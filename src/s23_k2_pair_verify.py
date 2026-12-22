"""Exact verifier (integers only, no import from the search code) for k = 2 counterexamples of pair type.  usage: file.json [...]
Space V = R phi + R^{ordered pairs (p,q), p != q}, dimension 1+n(n-1).  JSON data (rationals):
  g = [ga, gb, g0]           g_a  = phi + ga on (a,*), gb on (*,a), g0 on all other pairs
  w = [ac, ca, ax, xa, cx, xc, xx]   w_ac: values on the pairs (a,c),(c,a),(a,*),(*,a),(c,*),(*,c), other pairs (* = none of a,c)
  A_a = g_a g_a^T + sum_{c != a} w_ac w_ac^T   (rational, PSD by construction);  T = sum_ab A_b A_a^2 A_b, Q = sum_a A_a^4, W = T-Q = sum_{a != b}.
Checked: mu I - T > 0 and <psi, W psi> > (1-1/n) mu <psi,psi> for rational mu, psi.  Hence lam_max(W) > (1-1/n) lam_max(T), i.e. ||E_wo|| > ||E_wr||.
T commutes with S_n, and V is the orthogonal sum of span(phi, 1), {f(p)}+{f(q)} with sum f = 0, and the symmetric / antisymmetric functions with zero marginals.
Each summand of the last two kinds is spanned by the S_n-orbit of one vector (4-cycle, 3-cycle), so T is determined by its values on six explicit vectors,
which are computed here by exact integer arithmetic (residues mod primes < 2^20 in float64 matrix products, CRT with a rigorous size bound)."""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '2')
import sys, json, math, time
from fractions import Fraction as Fr
import numpy as np
def vectors(n, g, w):
    """V[a]: n x d integer matrix whose rows are g_a and the w_ac"""
    d = 1+n*(n-1); idx = {}; k = 1
    for p in range(n):
        for q in range(n):
            if p != q: idx[p, q] = k; k += 1
    pp = np.array([z[0] for z in idx]); qq = np.array([z[1] for z in idx]); V = np.zeros((n, n, d), dtype=object); one = g[3]
    for a in range(n):
        r = np.full(d-1, g[2], dtype=object); r[pp == a] = g[0]; r[qq == a] = g[1]; V[a, 0, 0] = one; V[a, 0, 1:] = r; i = 1
        for c in range(n):
            if c == a: continue
            r = np.full(d-1, w[6], dtype=object); r[pp == a] = w[2]; r[qq == a] = w[3]; r[pp == c] = w[4]; r[qq == c] = w[5]; r[idx[a, c]-1] = w[0]; r[idx[c, a]-1] = w[1]; V[a, i, 1:] = r; i += 1
    return V, idx, pp, qq
def primes(k):
    out = []; x = 2**20-1
    while len(out) < k:
        if all(x % y for y in range(3, int(x**.5)+1, 2)): out.append(x)
        x -= 2
    return out
def pd2(a, b, c): return a > 0 and a*c-b*b > 0
def verify(path):
    t0 = time.time(); J = json.load(open(path)); n = J['n']; g = [Fr(x) for x in J['g']]; w = [Fr(x) for x in J['w']]; mu = Fr(J['mu']); r = Fr(J['psi']); D = 1
    assert len(g) == 3 and len(w) == 7 and n >= 5
    for x in g+w: D = math.lcm(D, x.denominator)
    gi = [int(x*D) for x in g]+[D]; wi = [int(x*D) for x in w]; V, idx, pp, qq = vectors(n, gi, wi); d = V.shape[2]
    F = np.zeros((d, 6), dtype=object); F[0, 0] = 1; F[1:, 1] = 1; f = lambda z: (z == 0).astype(int)-(z == 1).astype(int); F[1:, 2] = f(pp); F[1:, 3] = f(qq)
    for (p, q), s in (((0, 1), 1), ((1, 2), -1), ((2, 3), 1), ((3, 0), -1)): F[idx[p, q], 4] += s; F[idx[q, p], 4] += s
    for p, q in ((0, 1), (1, 2), (2, 0)): F[idx[p, q], 5] += 1; F[idx[q, p], 5] -= 1
    # size bound: |A_a X|_inf <= N |X|_inf with N = max over rows of sum_i |V_i,row| * sum_col |V_i,col| ; T: four factors, n^2 terms
    av = np.abs(V[0]); N = max(sum(int(x)*int(y) for x, y in zip(col, av.sum(1))) for col in av.T[[0]+[idx[0, 1], idx[1, 0], idx[1, 2]]]); bound = 2*n*n*N**4*2+1; ps = primes(bound.bit_length()//19+2); mod = math.prod(ps); assert mod > 2*bound
    RT, RQ = [], []
    for p in ps:
        Vp = (V % p).astype(np.float64); Fp = (F % p).astype(np.float64); m = lambda A, B: np.mod(A@B, p)                       # inner dimension d < 2^12: sums below 2^52
        assert d < 4096; ap = lambda a, X: m(Vp[a].T, m(Vp[a], X)); Y = [ap(a, Fp) for a in range(n)]; X = np.concatenate(Y, 1); PX = np.zeros_like(X)
        for b in range(n): PX = np.mod(PX+ap(b, ap(b, X)), p)
        TF = np.zeros_like(Fp); QF = np.zeros_like(Fp)
        for a in range(n): TF = np.mod(TF+ap(a, PX[:, 6*a:6*a+6]), p); QF = np.mod(QF+ap(a, ap(a, ap(a, Y[a]))), p)
        RT.append(TF); RQ.append(QF)
    def crt(R):
        S = np.zeros(R[0].shape, dtype=object)
        for p, x in zip(ps, R): e = mod//p; S = S+x.astype(np.int64).astype(object)*(e*pow(e, -1, p) % mod)
        S = S % mod; return np.where(S > mod//2, S-mod, S)
    TF, QF = crt(RT), crt(RQ); K = D**8; checks = {}
    c = lambda M, i, k: Fr(int(M[i, k]), K); e = [0, idx[0, 1]]
    def coef(M, cols, probe):
        """M F_cols = F_cols * C : read C from the probe rows, then check every entry"""
        B = [[Fr(int(F[i, k])) for k in cols] for i in probe]; det = B[0][0]*B[1][1]-B[0][1]*B[1][0]; C = []
        for k in cols: y = [c(M, i, k) for i in probe]; C.append([(y[0]*B[1][1]-y[1]*B[0][1])/det, (B[0][0]*y[1]-B[1][0]*y[0])/det])
        ok = all(int(M[i, k])*1 == K*sum(C[j][l]*int(F[i, z]) for l, z in enumerate(cols)) for j, k in enumerate(cols) for i in range(d)); return C, ok
    CT, o1 = coef(TF, (0, 1), (0, 1)); CQ, o2 = coef(QF, (0, 1), (0, 1)); CS, o3 = coef(TF, (2, 3), (idx[0, 2], idx[2, 0])); checks['invariance'] = o1 and o2 and o3
    t2, t3 = c(TF, idx[0, 1], 4), c(TF, idx[0, 1], 5); checks['invariance'] &= all(int(TF[i, 4]) == K*t2*int(F[i, 4]) and int(TF[i, 5]) == K*t3*int(F[i, 5]) for i in range(d))
    nn = n*(n-1)
    # trivial part: Gram diag(1, nn).  form(M) = Gram*C ; std part: Gram |f|^2 [[n-1,-1],[-1,n-1]]
    t11, t21, t12, t22 = CT[0][0], CT[0][1], CT[1][0], CT[1][1]; checks['symmetric'] = t21*nn == t12; checks['T_trivial'] = pd2(mu-t11, -t21*nn, (mu-t22)*nn)
    G = [[n-1, -1], [-1, n-1]]; H = [[sum(G[i][l]*((mu if l == j else 0)-CS[j][l]) for l in range(2)) for j in range(2)] for i in range(2)]; checks['symmetric'] &= H[0][1] == H[1][0]; checks['T_std'] = pd2(H[0][0], H[0][1], H[1][1])
    checks['T_rest'] = t2 < mu and t3 < mu
    q11, q21, q22 = CQ[0][0], CQ[0][1], CQ[1][1]; val = (t11-q11)+2*r*nn*(t21-q21)+r*r*nn*(t22-q22); ex = val/(mu*(1+r*r*nn))-1+Fr(1, n); checks['violation'] = ex > 0
    ok = all(bool(x) for x in checks.values()); print(os.path.basename(path), 'n', n, 'd', d, 'REFUTED (exact)' if ok else 'FAILED', 'excess %.4e' % float(ex), {k: bool(v) for k, v in checks.items()}, 'digits', max(len(str(x)) for x in J['g']+J['w']), '%.1fs' % (time.time()-t0), flush=True); return ok
if __name__ == '__main__': sys.exit(0 if all([verify(p) for p in sys.argv[1:]]) else 1)
