"""Reduced blocks of T and W for the ordered-pairs model over any commutative ring (floats, Fractions, polynomials in n).
A vector fixed by the permutations of the unlabelled indices is stored by its values on pair types over labels 0..k-1 and '*' (n-k interchangeable indices)."""
def apply(a, v, k, n, g, w):
    """A_a v, a a label < k;  v = (phi, X), X[p][q], index k is '*'"""
    f, X = v; m = n-k; K = range(k+1); mult = lambda q: 1 if q < k else m
    R = []; C = []
    for p in K:
        r = c = 0
        for q in K:
            if p == q < k: continue
            h = mult(q) if q != p else m-1; r = r+h*X[p][q]; c = c+h*X[q][p]
        R.append(r); C.append(c)
    S = 0
    for p in K: S = S+mult(p)*R[p]
    t = f+g[0]*R[a]+g[1]*C[a]+g[2]*(S-R[a]-C[a]); cc = [0]*(k+1); Z = 0
    for c in K:
        if c == a: continue
        u, z = X[a][c], X[c][a]; cc[c] = (w[0]-w[2]-w[5]+w[6])*u+(w[1]-w[3]-w[4]+w[6])*z+(w[2]-w[6])*R[a]+(w[3]-w[6])*C[a]+(w[4]-w[6])*R[c]+(w[5]-w[6])*C[c]+w[6]*S; Z = Z+mult(c)*cc[c]
    Y = [[0]*(k+1) for _ in K]
    for p in K:
        for q in K:
            if p == q < k: continue
            if p == a: Y[p][q] = t*g[0]+(w[0]-w[2])*cc[q]+w[2]*Z
            elif q == a: Y[p][q] = t*g[1]+(w[1]-w[3])*cc[p]+w[3]*Z
            else: Y[p][q] = t*g[2]+(w[4]-w[6])*cc[p]+(w[5]-w[6])*cc[q]+w[6]*Z
    return t, Y
def lift(v, k):
    """add one label (split it off '*')"""
    f, X = v; i = lambda p: min(p, k); return f, [[0 if p == q <= k else X[i(p)][i(q)] for q in range(k+2)] for p in range(k+2)]
def ip(u, v, k, n):
    m = n-k; s = u[0]*v[0]
    for p in range(k+1):
        for q in range(k+1):
            if p == q < k: continue
            h = (m*(m-1) if q == p else m) if p == k or q == k else 1
            s = s+h*u[1][p][q]*v[1][p][q]
    return s
def forms(vs, k, n, g, w):
    """matrices <v_i,v_j>, <v_i,T v_j>, <v_i,Q v_j>;  <u,T v> = sum_{a,b} <A_a A_b u, A_a A_b v>, <u,Q v> = sum_a <A_a^2 u, A_a^2 v>"""
    r = len(vs); I = [(i, j) for i in range(r) for j in range(i, r)]; T = {x: 0 for x in I}; Q = {x: 0 for x in I}
    for b in range(k+1):
        V = vs; kb = k; hb = 1
        if b == k: V = [lift(v, k) for v in vs]; kb = k+1; hb = n-k
        U = [apply(b, v, kb, n, g, w) for v in V]
        for a in range(kb+1):
            X = U; ka = kb; ha = hb
            if a == kb: X = [lift(v, kb) for v in U]; ka = kb+1; ha = hb*(n-kb)
            Y = [apply(a, v, ka, n, g, w) for v in X]
            for i, j in I:
                z = ha*ip(Y[i], Y[j], ka, n); T[i, j] = T[i, j]+z
                if a == b: Q[i, j] = Q[i, j]+z
    sym = lambda D: [[D[min(i, j), max(i, j)] for j in range(r)] for i in range(r)]
    return [[ip(vs[i], vs[j], k, n) for j in range(r)] for i in range(r)], sym(T), sym(Q)
def tab(k, f): return [[0 if p == q < k else f(p, q) for q in range(k+1)] for p in range(k+1)]
e = lambda p: (p == 0)-(p == 1)
TRIV = [(1, [[0]]), (0, [[1]])], 0
STD = [(0, tab(2, lambda p, q: e(p))), (0, tab(2, lambda p, q: e(q)))], 2
S2 = [(0, tab(4, lambda p, q: {(0, 2): 1, (0, 3): -1, (1, 2): -1, (1, 3): 1}.get((min(p, q), max(p, q)), 0)))], 4
S11 = [(0, tab(3, lambda p, q: {(0, 1): 1, (1, 2): 1, (2, 0): 1, (1, 0): -1, (2, 1): -1, (0, 2): -1}.get((p, q), 0)))], 3
