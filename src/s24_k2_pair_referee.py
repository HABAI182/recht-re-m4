"""Independent exact referee for workspace/s23_k2_witness_n{39..49}.json.  Standard library only; imports nothing from this project.

Model.  V = R phi + R^{(p,q): p != q}, d = 1+n(n-1).  A_a = g_a g_a^T + sum_{c != a} w_ac w_ac^T, a = 0..n-1, where
  g_a  = phi + g[0] sum_x e_(a,x) + g[1] sum_x e_(x,a) + g[2] sum_{x,y != a} e_(x,y)
  w_ac = value w[0..6] on the pairs  (a,c) (c,a) (a,x) (x,a) (c,x) (x,c) (x,y),   x, y not in {a,c};  no phi component.
Each A_a is a sum of squares, so it is PSD.  P = sum A_a^2, T = sum A_a P A_a, Q = sum A_a^4, W = T - Q.
k = 2 inequality:  lam_max(W)/(n(n-1)) <= lam_max(T)/n^2.  Refuted if T <= mu and <psi,W psi> > (1-1/n) mu <psi,psi>.

Method.  No reduced formula is used.  All operators are applied to full vectors of length d in exact integer arithmetic.
Since A_{s(a)} = s A_a s^-1 for s in S_n, T commutes with S_n.  V = 2*(n) + 2*(n-1,1) + (n-2,2) + (n-2,1,1).  For each irreducible we take
the images of ONE vector under a basis of the intertwiners; mu - T >= 0 iff the matrix <v_i,(mu-T)v_j> is >= 0 for every irreducible (Schur).
Self-test at n = 5, 6, 7: dense d x d matrices from the definition agree with the vector routine entry by entry, and T acts on the four
isotypic types as claimed.   usage: s24_k2_pair_referee.py [n ...]"""
import sys, json, os, random, time
from fractions import Fraction as F
from math import lcm
from concurrent.futures import ProcessPoolExecutor
WS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'workspace')

class Model:
    """integer model: vectors g, w multiplied by D, so A is multiplied by D^2 and T, Q, W by D^8"""
    def __init__(s, n, g, w):
        s.n = n; s.D = 1
        for x in list(g)+list(w): s.D = lcm(s.D, F(x).denominator)
        s.g = [int(F(x)*s.D) for x in g]; s.w = [int(F(x)*s.D) for x in w]
    def A(s, a, v):
        """A_a v;  v = (phi coordinate, n x n table with zero diagonal)"""
        n, g, w = s.n, s.g, s.w; f, X = v; R = [sum(r) for r in X]; C = [sum(X[p][q] for p in range(n)) for q in range(n)]; S = sum(R)
        t = s.D*f+g[0]*R[a]+g[1]*C[a]+g[2]*(S-R[a]-C[a])                                # <g_a, v>
        c_ = [0]*n
        for c in range(n):                                                              # <w_ac, v>
            if c != a:
                u, z = X[a][c], X[c][a]
                c_[c] = w[0]*u+w[1]*z+w[2]*(R[a]-u)+w[3]*(C[a]-z)+w[4]*(R[c]-z)+w[5]*(C[c]-u)+w[6]*(S-R[a]-C[a]-R[c]-C[c]+u+z)
        Z = sum(c_); Y = [[0]*n for _ in range(n)]
        for p in range(n):
            for q in range(n):
                if p == q: continue
                if p == a: Y[p][q] = t*g[0]+w[0]*c_[q]+w[2]*(Z-c_[q])                   # pair (a,q)
                elif q == a: Y[p][q] = t*g[1]+w[1]*c_[p]+w[3]*(Z-c_[p])                 # pair (p,a)
                else: Y[p][q] = t*g[2]+w[4]*c_[p]+w[5]*c_[q]+w[6]*(Z-c_[p]-c_[q])       # (p,q): c = p, c = q, other c
        return s.D*t, Y
    def add(s, u, v): return u[0]+v[0], [[x+y for x, y in zip(a, b)] for a, b in zip(u[1], v[1])]
    def zero(s): return 0, [[0]*s.n for _ in range(s.n)]
    def TQ(s, v):
        """T v and Q v"""
        Av = [s.A(a, v) for a in range(s.n)]; T = s.zero(); Q = s.zero()
        for a in range(s.n):
            A2 = s.A(a, Av[a]); Q = s.add(Q, s.A(a, s.A(a, A2)))
        for b in range(s.n):
            Pu = s.zero()
            for a in range(s.n): Pu = s.add(Pu, s.A(a, s.A(a, Av[b])))
            T = s.add(T, s.A(b, Pu))
        return T, Q
    def P(s, v):
        r = s.zero()
        for a in range(s.n): r = s.add(r, s.A(a, s.A(a, v)))
        return r
def ip(u, v): return u[0]*v[0]+sum(x*y for a, b in zip(u[1], v[1]) for x, y in zip(a, b))
def table(n, f): return [[f(p, q) if p != q else 0 for q in range(n)] for p in range(n)]
def isotypic(n):
    """type -> images of one vector of the irreducible under independent intertwiners into V"""
    e = lambda p: (p == 0)-(p == 1); O = table(n, lambda p, q: 0); one = {(0, 1): 1, (1, 2): 1, (2, 0): 1, (1, 0): -1, (2, 1): -1, (0, 2): -1}
    s = {(0, 2): 1, (0, 3): -1, (1, 2): -1, (1, 3): 1}
    return {'(n)': [(1, O), (0, table(n, lambda p, q: 1))], '(n-1,1)': [(0, table(n, lambda p, q: e(p))), (0, table(n, lambda p, q: e(q)))],
            '(n-2,2)': [(0, table(n, lambda p, q: s.get((p, q), 0)+s.get((q, p), 0)))], '(n-2,1,1)': [(0, table(n, lambda p, q: one.get((p, q), 0)))]}
def ldl(M):
    M = [r[:] for r in M]; piv = []
    for i in range(len(M)):
        piv.append(M[i][i])
        if M[i][i] <= 0: return piv, False
        for j in range(i+1, len(M)):
            c = M[j][i]/M[i][i]; M[j] = [x-c*y for x, y in zip(M[j], M[i])]
    return piv, True
def rayleigh(m, r):
    """psi = phi + r * (all-ones): <psi,Tpsi>, <psi,Qpsi>, |psi|^2 in true units; T by P: <psi,Tpsi> = sum_b <A_b psi, P A_b psi> = sum_{a,b} |A_a A_b psi|^2"""
    n, D = m.n, m.D; k = r.denominator; psi = (k, table(n, lambda p, q: r.numerator)); T, Q = m.TQ(psi); s = F(1, k*k*D**8); return ip(psi, T)*s, ip(psi, Q)*s, F(ip(psi, psi), k*k)
def check(n, wit, verbose=True):
    assert wit['k'] == 2 and wit['n'] == n and wit['d'] == 1+n*(n-1) and len(wit['g']) == 3 and len(wit['w']) == 7
    m = Model(n, wit['g'], wit['w']); mu = F(wit['mu']); ok = mu > 0; slack = {}; s = F(1, m.D**8)
    for name, vs in isotypic(n).items():
        Tv = [m.TQ(v)[0] for v in vs]; k = len(vs); M = [[mu*ip(vs[i], vs[j])-ip(vs[i], Tv[j])*s for j in range(k)] for i in range(k)]
        ok &= all(M[i][j] == M[j][i] for i in range(k) for j in range(k))
        piv, pos = ldl(M); ok &= pos; slack[name] = [float(p/(mu*ip(v, v))) for p, v in zip(piv, vs)]
    t, q, N = rayleigh(m, F(wit['psi'])); ex = (t-q)/(N*mu)-(1-F(1, n)); ok &= ex > 0 and N > 0
    if verbose: print('n', n, 'd', 1+n*(n-1), 'mu-T pivots/(mu|v|^2):', {a: ['%.1e' % x for x in b] for a, b in slack.items()}, 'excess %.4e' % float(ex), 'PASS' if ok else 'FAIL', flush=True)
    return ok
def selftest():
    rnd = random.Random(24); ok = True
    for n in (5, 6, 7):
        g = [F(rnd.randint(-9, 9), rnd.randint(1, 5)) for _ in range(3)]; w = [F(rnd.randint(-9, 9), rnd.randint(1, 5)) for _ in range(7)]
        ix = [(p, q) for p in range(n) for q in range(n) if p != q]; d = 1+len(ix); A = []
        for a in range(n):
            vec = [[F(1)]+[g[0] if p == a else g[1] if q == a else g[2] for p, q in ix]]
            for c in range(n):
                if c == a: continue
                def val(p, q):
                    if (p, q) == (a, c): return w[0]
                    if (p, q) == (c, a): return w[1]
                    if p == a: return w[2]
                    if q == a: return w[3]
                    if p == c: return w[4]
                    if q == c: return w[5]
                    return w[6]
                vec.append([F(0)]+[val(p, q) for p, q in ix])
            A.append([[sum(v[i]*v[j] for v in vec) for j in range(d)] for i in range(d)])
        m = Model(n, g, w); den = m.D**2; AI = [[[int(x*den) for x in r] for r in M] for M in A]; assert all(F(y, den) == x for M, N in zip(A, AI) for r, z in zip(M, N) for x, y in zip(r, z))
        mul = lambda X, Y: (lambda Yt: [[sum(a*b for a, b in zip(r, c)) for c in Yt] for r in X])(list(zip(*Y))); plus = lambda L: [[sum(z) for z in zip(*rows)] for rows in zip(*L)]
        A2 = [mul(X, X) for X in AI]; P = plus(A2); T = plus([mul(X, mul(P, X)) for X in AI]); Q = plus([mul(X, X) for X in A2])
        W = plus([mul(AI[b], mul(A2[a], AI[b])) for a in range(n) for b in range(n) if a != b]) if n < 7 else [[x-y for x, y in zip(r, s)] for r, s in zip(T, Q)]
        ok &= all(W[i][j] == T[i][j]-Q[i][j] for i in range(d) for j in range(d))
        flat = lambda v: [v[0]]+[v[1][p][q] for p, q in ix]; diff = 0
        for j in range(d):
            e = (int(j == 0), table(n, lambda p, q: int(j > 0 and ix[j-1] == (p, q)))); t, q = m.TQ(e); pv = flat(m.P(e)); t, q = flat(t), flat(q)
            diff += sum(t[i] != T[i][j] or q[i] != Q[i][j] or pv[i] != P[i][j] for i in range(d))
        ok &= diff == 0; tr = 0; dims = {'(n)': 1, '(n-1,1)': n-1, '(n-2,2)': n*(n-3)//2, '(n-2,1,1)': (n-1)*(n-2)//2}
        for name, vs in isotypic(n).items():                                      # T v_i lies in span(v_j); trace of T is recovered from the reduced blocks
            f = [flat(v) for v in vs]; Tf = [[sum(x*y for x, y in zip(r, v)) for r in T] for v in f]; dot = lambda a, b: sum(x*y for x, y in zip(a, b)); G = [[F(dot(a, b)) for b in f] for a in f]; M = [[F(dot(a, b)) for b in Tf] for a in f]
            if len(f) == 1: L = [[M[0][0]/G[0][0]]]
            else: D = G[0][0]*G[1][1]-G[0][1]*G[1][0]; L = [[(G[1][1]*M[0][j]-G[0][1]*M[1][j])/D for j in (0, 1)], [(G[0][0]*M[1][j]-G[1][0]*M[0][j])/D for j in (0, 1)]]
            ok &= all(Tf[j][i] == sum(L[k][j]*f[k][i] for k in range(len(f))) for j in range(len(f)) for i in range(d)); tr += dims[name]*sum(L[k][k] for k in range(len(f)))
        ok &= sum(dims[k]*len(v) for k, v in isotypic(n).items()) == d and tr == sum(T[i][i] for i in range(d))
        print('selftest n', n, 'd', d, 'entries of P, T, Q that differ from the dense matrices:', diff, 'isotypic blocks and trace:', 'PASS' if ok else 'FAIL', flush=True)
    return ok
def negative_controls():
    """a wrong n, or mu lowered by 1e-3, must be rejected"""
    w = json.load(open(os.path.join(WS, 's23_k2_witness_n39.json'))); a = dict(w); a['mu'] = str(F(w['mu'])*F(999, 1000)); b = dict(w); b['n'] = 30; b['d'] = 871; r = not check(39, a, False) and not check(30, b, False); print('negative controls rejected:', r, flush=True); return r
if __name__ == '__main__':
    args = sys.argv[1:]; ns = [int(x) for x in args] or list(range(39, 50)); t0 = time.time()
    with ProcessPoolExecutor(max_workers=min(8, os.cpu_count() or 1)) as ex:                 # the parts are independent of each other
        jobs = [] if args else [ex.submit(selftest), ex.submit(negative_controls)]
        jobs += [ex.submit(check, n, json.load(open(os.path.join(WS, 's23_k2_witness_n%d.json' % n)))) for n in ns]; res = [j.result(timeout=600) for j in jobs]
    ok = len(res) == len(ns)+(0 if args else 2) and all(r is True for r in res)
    print('ALL PASS' if ok else 'FAILED', len(res), 'parts', '%.0fs' % (time.time()-t0)); sys.exit(0 if ok else 1)
