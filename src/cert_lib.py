"""Exact certificates:  target(p) = sum_blocks <G, E[p]>  for every pattern p,  G PSD.
Float: maximise the scaled margin t.  Exact: round to a dyadic grid, repair the linear identities exactly (p-adic solve), check residual 0 and LDL^T pivots."""
from ncsos_lib import *
import numpy as np, clarabel, time
from scipy import sparse
from math import lcm, gcd
P31 = 2147483629

def system(blk, target):
    """vars = upper-triangular Gram entries; returns varlist, dict eq p-> {var:coef}, scale"""
    var = [(b, i, j) for b, (_, _, B, _) in enumerate(blk) for i in range(len(B)) for j in range(i, len(B))]; ix = {v: k for k, v in enumerate(var)}
    eq = {}
    for b, (_, _, B, E) in enumerate(blk):
        for i in range(len(B)):
            for j in range(i, len(B)):
                for p, c in E[i][j].items(): eq.setdefault(p, {})[ix[(b, i, j)]] = c*(1 if i == j else 2)
    for p in target: eq.setdefault(p, {})
    return var, ix, eq
def center(blk, target, n, D=None, tol=1e-9, verbose=False, tmax=None, scale=None):
    """max t: G_b - t*Diag(D_b)^-2.. ; D_b[i] = size of basis vector i (moment scale).  returns t, list of G, status"""
    var, ix, eq = system(blk, target); fn = float(n); sc = scale or (lambda p: 1/ff(fn, len(set(p))) if p else 1.0)
    if D is None: D = [[max([abs(float(c))*sc(p) for p, c in E[i][i].items()] or [1.0])**-.5 for i in range(len(B))] for _, _, B, E in blk]
    nv = len(var)+1; T = len(var); rows, cols, vals, b = [], [], [], []; r = 0         # G_ij = D_i D_j H_ij
    for p, e in eq.items():
        cf = [float(c)*sc(p)*D[var[v][0]][var[v][1]]*D[var[v][0]][var[v][2]] for v, c in e.items()]; m = 1.0 if scale is None else 1/max(abs(x) for x in cf)
        for v, x in zip(e, cf): rows.append(r); cols.append(v); vals.append(x*m)
        b.append(float(target.get(p, 0))*sc(p)*m); r += 1
    cones = [clarabel.ZeroConeT(r)]
    for bb, (_, _, B, _) in enumerate(blk):
        k = len(B)
        for j in range(k):
            for i in range(j+1):
                rows.append(r); cols.append(ix[(bb, i, j)]); vals.append(-1.0 if i == j else -2**.5)
                if i == j: rows.append(r); cols.append(T); vals.append(1.0)
                b.append(0.0); r += 1
        cones.append(clarabel.PSDTriangleConeT(k))
    if tmax is not None: rows.append(r); cols.append(T); vals.append(1.0); b.append(tmax); r += 1; cones.append(clarabel.NonnegativeConeT(1))
    A = sparse.csc_matrix((vals, (rows, cols)), shape=(r, nv)); q = np.zeros(nv); q[T] = -1
    st = clarabel.DefaultSettings(); st.verbose = verbose; st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol; st.max_iter = 200; st.time_limit = 60.0; st.max_threads = 1
    s = clarabel.DefaultSolver(sparse.csc_matrix((nv, nv)), q, A, np.array(b), cones, st).solve(); x = np.array(s.x)
    G = []
    for bb, (_, _, B, _) in enumerate(blk):
        k = len(B); g = np.zeros((k, k))
        for i in range(k):
            for j in range(i, k): g[i, j] = g[j, i] = x[ix[(bb, i, j)]]*D[bb][i]*D[bb][j]
        G.append(g)
    return x[T], G, str(s.status), D

# ---------- exact linear repair
def modsolve_setup(rowsd, ncol, order):
    """rowsd: list of sparse integer rows. choose independent rows R and pivot columns C (earlier in `order` preferred) mod P31; return R, C, inverse mod p"""
    m = len(rowsd); M = np.zeros((m, ncol), dtype=np.int64); pos = {c: i for i, c in enumerate(order)}
    for i, e in enumerate(rowsd):
        for c, v in e.items(): M[i, pos[c]] = v % P31
    I = np.eye(m, dtype=np.int64); M = np.concatenate([M, I], 1); piv = []; rowsleft = list(range(m)); r = 0; perm = list(range(m))
    for c in range(ncol):
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        k = r+nz[0]
        if k != r: M[[r, k]] = M[[k, r]]
        inv = pow(int(M[r, c]), P31-2, P31); M[r] = M[r]*inv % P31
        o = np.nonzero(M[:, c])[0]; o = o[o != r]
        if len(o): M[o] = (M[o]-(M[o, c][:, None]*M[r][None, :]) % P31) % P31
        piv.append(order[c]); r += 1
        if r == m: break
    return piv, M[:r, ncol:], M[r:, ncol:]          # x_piv = inv @ rhs (mod p);  left kernel rows must kill the rhs
def exact_repair(rowsd, rhs, x0, order, setup=None):
    """rowsd integer sparse rows, rhs Fractions, x0 list of Fractions -> exact solution differing from x0 only in pivot columns"""
    piv, inv, ker = setup or modsolve_setup(rowsd, len(x0), order)
    res = [Fr(b)-sum(c*x0[v] for v, c in e.items()) for e, b in zip(rowsd, rhs)]
    den = 1
    for q in res: den = lcm(den, q.denominator)
    R = [int(q*den) for q in res]; pset = {c: i for i, c in enumerate(piv)}
    sub = [[(pset[v], c) for v, c in e.items() if v in pset] for e in rowsd]
    # Dixon lifting
    mod = 1; y = [0]*len(piv); r = R[:]; bound = None; hi = (inv >> 16).astype(np.float64); lo = (inv & 65535).astype(np.float64); step = 0
    while True:
        rv = np.array([a % P31 for a in r], dtype=np.int64); r1 = (rv >> 16).astype(np.float64); r0 = (rv & 65535).astype(np.float64)
        # exact products below 2^53: 2^15*2^16*m
        a11 = [int(v) for v in hi@r1]; a10 = [int(v) for v in hi@r0]; a01 = [int(v) for v in lo@r1]; a00 = [int(v) for v in lo@r0]
        d = [((a << 32)+((b+c) << 16)+e) % P31 for a, b, c, e in zip(a11, a10, a01, a00)]
        y = [a+b*mod for a, b in zip(y, d)]; mod *= P31; step += 1
        r = [(a-sum(c*d[k] for k, c in s)) for a, s in zip(r, sub)]
        if any(a % P31 for a in r): raise ValueError('inconsistent system')
        r = [a//P31 for a in r]
        if all(a == 0 for a in r): sol = [Fr(a) for a in y]; break
        if step in (4, 8, 16, 32, 64, 128, 256, 400):
            sol = ratrec(y, mod)
            if sol and all(sum(c*sol[k] for k, c in s) == b for s, b in zip(sub, R)): break
            if step == 400: raise ValueError('lifting did not converge')
    x = list(x0)
    for c, v in zip(piv, sol): x[c] += v/den
    return x
def ratrec(y, mod):
    from math import isqrt
    B = isqrt(mod//2); out = []; cd = 1
    for a in y:
        a = a*cd % mod; r0, r1, s0, s1 = mod, a, 0, 1
        while r1 > B: q = r0//r1; r0, r1, s0, s1 = r1, r0-q*r1, s1, s0-q*s1
        if s1 == 0 or abs(s1) > B: return None
        if s1 < 0: r1, s1 = -r1, -s1
        out.append(Fr(r1, s1*cd)); cd *= s1
        if cd > B: return None
    return out
def ldl(G):
    """exact LDL^T; returns pivots or None. zero pivots allowed only with zero column"""
    k = len(G); M = [r[:] for r in G]; piv = []
    for p in range(k):
        d = M[p][p]; piv.append(d)
        if d < 0: return None
        if d == 0:
            if any(M[p][j] != 0 for j in range(p, k)): return None
            continue
        for i in range(p+1, k):
            if M[i][p] != 0:
                q = M[i][p]/d
                for j in range(p+1, k): M[i][j] -= q*M[p][j]
    return piv
