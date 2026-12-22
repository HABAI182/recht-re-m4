"""Exact counterexamples to the Recht-Re second (weak-variance) inequality at (k,n)=(7,7),(8,9) [and (8,8)].
Part A: De Sa family over Q(sqrt2) in weighted rational coordinates.  Part B: pure-Q symmetric PSD matrices, inequality certified with Fractions only.
E_wo = ((n-k)!/n!) sum_{distinct} A_{ik}..A_{i1} A_{i1}..A_{ik},  E_wr = n^-k sum_all.  Violation: x^T E_wo x > t x^T x with E_wr <= t I.
usage: wv_exact_witnesses.py exact2 k n | rational k n DEN [out]"""
import sys, json, time
from fractions import Fraction as Fr
t0 = time.time(); mode, k, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
def popmasks(j): return [m for m in range(1 << n) if bin(m).count('1') == j]
def den_():
    d = 1
    for j in range(k): d *= n-j
    return d
if mode == 'exact2':
    # numbers a+b*sqrt2 as pairs
    class Z:
        __slots__ = ('a', 'b')
        def __init__(s, a, b=0): s.a = a; s.b = b
        def __add__(s, o): return Z(s.a+o.a, s.b+o.b)
        def __sub__(s, o): return Z(s.a-o.a, s.b-o.b)
        def __mul__(s, o): return Z(s.a*o.a+2*s.b*o.b, s.a*o.b+s.b*o.a)
        def zero(s): return s.a == 0 and s.b == 0
        def pos(s):   # sign of a+b sqrt2
            a, b = s.a, s.b
            if a >= 0 and b >= 0: return a > 0 or b > 0
            if a <= 0 and b <= 0: return False
            return a*a > 2*b*b if a > 0 else 2*b*b > a*a
        def __repr__(s): return '%s+%s*sqrt2' % (s.a, s.b)
    # coordinates (u ; c*e_i), c^2=n/(n-1): form diag(1,c^2,..). A_j = I + uz^T+zu^T, on span(u,z_j) eigenvalues 2,0; B_j=A_j^(1/2): B_j = I + (1/r2-1)(P) + (1/r2)(uz^T+zu^T), P=uu^T+z z^T
    c2 = Fr(n, n-1); f = [[Fr(int(i == j))-Fr(1, n) for i in range(n)] for j in range(n)]; h = Z(Fr(0), Fr(1, 2)); hm = Z(Fr(-1), Fr(1, 2)); N = n+1
    B = []
    for j in range(n):
        M = [[Z(Fr(int(a == b))) for b in range(N)] for a in range(N)]; M[0][0] = M[0][0]+hm
        for i in range(n):
            M[0][i+1] = M[0][i+1]+h*Z(c2*f[j][i]); M[i+1][0] = M[i+1][0]+h*Z(f[j][i])
            for l in range(n): M[i+1][l+1] = M[i+1][l+1]+hm*Z(f[j][i]*c2*f[j][l])
        B.append(M)
    G = [Fr(1)]+[c2]*n
    def mm(X, Y): return [[sum((X[a][b]*Y[b][c] for b in range(N)), Z(Fr(0))) for c in range(N)] for a in range(N)]
    selfadj = all((Z(G[a])*M[a][b]-Z(G[b])*M[b][a]).zero() for M in B for a in range(N) for b in range(N)); S = [[Z(Fr(0))]*N for _ in range(N)]; psd = True
    for M in B:                 # PSD: minimal polynomial B(B-1)(B-sqrt2)=0 -> eigenvalues in {0,1,sqrt2}
        M2 = mm(M, M); M3 = mm(M2, M); r2 = Z(Fr(0), Fr(1)); on = Z(Fr(1), Fr(1))
        psd &= all((M3[a][b]-on*M2[a][b]+r2*M[a][b]).zero() for a in range(N) for b in range(N)); S = [[S[a][b]+M2[a][b] for b in range(N)] for a in range(N)]
    unital = all((S[a][b]-Z(Fr(n if a == b else 0))).zero() for a in range(N) for b in range(N))
    # by unitality E_wr=I. <u,E_wo u> = (1/(n)_k) sum over tuples |B_{i1}..B_{ik} u|^2, recursion over subsets on the state u u^* : X -> sum B X B
    dp = {0: [[Z(Fr(int(a == b))) for b in range(N)] for a in range(N)]}
    # S_n symmetry: E_wo commutes with permutations fixing u, so E_wo u = lam u; use representative subset {0..j-1} at each step (X_mask depends only on the mask up to permutation)
    def perm(M, p): return [[M[p[a]][p[b]] for b in range(N)] for a in range(N)]
    X = dp[0]                  # X_j := sum over orderings of {0..j-1} of B_{ij}..B_{i1}B_{i1}..B_{ij}
    for j in range(1, k+1):
        Y = [[Z(Fr(0))]*N for _ in range(N)]
        for l in range(j):     # last index l; the rest {0..j-1}\{l} is the image of {0..j-2} under the transposition (l, j-1)
            p = list(range(N)); p[l+1], p[j] = j, l+1; R = mm(mm(B[l], perm(X, p)), B[l]); Y = [[Y[a][b]+R[a][b] for b in range(N)] for a in range(N)]
        X = Y
    fk = 1
    for j in range(2, k+1): fk *= j
    lam = X[0][0]*Z(Fr(1, fk))       # <u, avg over k-subsets>, all subsets give the same value since u is invariant
    print((k, n), 'B_j self-adjoint for the positive form:', selfadj, ' spec in {0,1,sqrt2}:', psd, ' sum B_j^2 = nI:', unital, ' <u,E_wo u> =', lam, '= %.10f' % (float(lam.a)+2**.5*float(lam.b)), ' >1 exactly:', (lam-Z(Fr(1))).pos(), '%.1fs' % (time.time()-t0)); sys.exit(0 if selfadj and psd and unital and (lam-Z(Fr(1))).pos() else 1)
# ---- pure rational witness: real symmetric B_j = round(DEN*M_j)/DEN + PSD fix, simplex coordinates in R^d, d=n
import os; os.environ['OPENBLAS_NUM_THREADS'] = '1'; import numpy as np
DEN = int(sys.argv[4]); u = np.ones(n)/n**.5; P = np.eye(n); Z_ = [(n/(n-1))**.5*(P[j]-1/n) for j in range(n)]
# orthonormal basis: u first, Helmert basis for the complement
H = np.zeros((n, n)); H[0] = u
for i in range(1, n): H[i, :i] = 1; H[i, i] = -i; H[i] /= (i*(i+1))**.5
def intmm(X, Y): return [[sum(a*b for a, b in zip(r, c)) for c in zip(*Y)] for r in X]
def exact(I, D):           # I: list of integer symmetric matrices, B=I/D
    d = len(I[0])
    def psd(M):
        A = [[Fr(x) for x in r] for r in M]
        for p in range(d):
            if A[p][p] < 0 or (A[p][p] == 0 and any(A[p][q] for q in range(p, d))): return False
            if A[p][p]:
                for i in range(p+1, d):
                    q = A[i][p]/A[p][p]
                    if q: A[i] = [x-q*y for x, y in zip(A[i], A[p])]
        return True
    if not all(M[a][b] == M[b][a] for M in I for a in range(d) for b in range(d)) or not all(psd(M) for M in I): return None
    idm = [[int(a == b) for b in range(d)] for a in range(d)]; X = idm
    for _ in range(k):
        Y = [[0]*d for _ in range(d)]
        for M in I: R = intmm(intmm(M, X), M); Y = [[x+y for x, y in zip(r, s)] for r, s in zip(Y, R)]
        X = Y
    dp = {0: idm}
    for j in range(1, k+1):
        nd = {}
        for m in popmasks(j):
            Y = np.zeros((d, d), dtype=object)
            for i in range(n):
                if m >> i & 1: Y = Y+NM[i].dot(dp_[m ^ (1 << i)]).dot(NM[i]) if j > 0 else Y
            nd[m] = Y
        dp_.clear(); dp_.update(nd)
    S = sum(dp_.values()); return X, S, psd
def isqrtfix(): pass
B0 = []
for j in range(n):
    z = Z_[j]; Pz = np.outer(u, u)+np.outer(z, z); w = u+z; B0.append(H@(np.eye(n)-Pz+np.outer(w, w)/2**.5)@H.T)
lift = float(sys.argv[6]) if len(sys.argv) > 6 else 0.0
I = [np.rint(DEN*(b+lift*np.eye(n))).astype(int) for b in B0]; NM = [np.array([[int(x) for x in r] for r in m], dtype=object) for m in I]; dp_ = {0: np.array([[int(a == b) for b in range(n)] for a in range(n)], dtype=object)}
r = exact([[[int(x) for x in q] for q in m] for m in I], DEN)
if r is None: print((k, n), 'DEN', DEN, 'rounded matrices not PSD (min eig %.1e)' % min(np.linalg.eigvalsh(m/DEN)[0] for m in I)); sys.exit(1)
X, S, psd = r; d = n
fw = np.array([[float(Fr(x, DEN**(2*k)*n**k)) for x in q] for q in X]); fs = np.array([[float(Fr(int(x), DEN**(2*k)*den_())) for x in q] for q in S]); lw = np.linalg.eigvalsh(fw)[-1]; ls, V = np.linalg.eigh(fs)
t = Fr(int((lw+0.25*(ls[-1]-lw))*10**4)+1, 10**4) if ls[-1] > lw else None
if t is None: print((k, n), 'DEN', DEN, 'no violation', ls[-1]/lw); sys.exit(1)
x = [int(round(a)) for a in V[:, -1]/abs(V[:, -1]).max()*10]; nk = n**k*DEN**(2*k)
okwr = psd([[t*nk*(a == b)-X[a][b] for b in range(d)] for a in range(d)]); q = Fr(sum(x[a]*int(S[a][b])*x[b] for a in range(d) for b in range(d)), DEN**(2*k)*den_()); okwo = q > t*sum(a*a for a in x)
print((k, n), 'DEN', DEN, 'lift', lift, 'dim', d, 'ratio %.6f' % (ls[-1]/lw), 't =', t, 'x =', x, ' PSD: True  E_wr<=tI:', okwr, ' x^T E_wo x > t|x|^2:', okwo, ' x^T E_wo x/|x|^2 = %.6f' % float(q/sum(a*a for a in x)), 'max entry', max(abs(int(v)) for m in I for v in m.ravel()), '%.1fs' % (time.time()-t0))
if okwr and okwo and len(sys.argv) > 5: json.dump(dict(k=k, n=n, dim=d, field='Q', denominator=DEN, integer_matrices=[[[int(v) for v in r] for r in m] for m in I], t=str(t), x=x, statement='A_i=M_i/denominator PSD; ||E_wr||<=t; x^T E_wo x > t x^T x', ratio_float=float(ls[-1]/lw)), open(sys.argv[5], 'w'))
sys.exit(0 if okwr and okwo else 1)
