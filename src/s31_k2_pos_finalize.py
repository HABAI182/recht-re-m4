"""Write the two exact certificates as pure-integer JSON with the lower triangular matrices of the diagonal-dominance test.
 M_F(n)[i,j] = E_F(n) n^(w_i+w_j) sum_r (n1-n)^(g-r) (n-n0)^r B_r[i,j],  Q(n) = q n^S;  polynomials in n, constant term first."""
from s31_k2_pos_round import *; import mpmath as mp
mp.mp.dps = 80
def dd(C, T):
    n = len(C); CT = [[sum(C[i][k]*T[k][j] for k in range(j, n)) for j in range(n)] for i in range(n)]; B = [[sum(T[k][i]*CT[k][j] for k in range(i, n)) for j in range(n)] for i in range(n)]
    return all(sum(map(abs, r)) <= 2*r[i] for i, r in enumerate(B))
def transform(C, ker):
    """integer lower triangular T with positive diagonal and T^t C T diagonally dominant; kernel vectors are columns of T"""
    n = len(C); a = {min(v): v for v in ker}; ix = [i for i in range(n) if i not in a]; m = len(ix); J = ix[::-1]; T0 = None
    if m:
        L = mp.cholesky(mp.matrix([[mp.mpf(C[i][j]) for j in J] for i in J])); U = mp.matrix(m, m)
        for i in range(m):
            for j in range(m): U[i, j] = L[m-1-i, m-1-j]
        T0 = (U.T)**-1
    for p in range(1, 60):
        T = [[0]*n for _ in range(n)]
        for j, v in a.items():
            for i, c in v.items(): T[i][j] = c*(1 if v[j] > 0 else -1)
        for y in range(m):
            s = mp.mpf(2)**p/max(abs(T0[x, y]) for x in range(m))
            for x in range(y, m): T[ix[x]][ix[y]] = int(mp.nint(T0[x, y]*s))
        g = [T[j][j] for j in range(n)]
        if min(g) > 0 and dd(C, T): return T, p
    raise ValueError('no transform')
def export(tag, src, faces, name):
    d = pickle.load(open(SCR+r'\%s.pkl' % src, 'rb')); C = Cert(d['n1'], d['drop'], cab=d['cab'], faces=faces); R = Rounder(C); q = d['q']; assert all(sum(c*q[v] for v, c in r.items()) == b for r, b, _, _ in C.rows); den = 1
    for v in q: den = lcm(den, v.denominator)
    a, b, k = C.cab; gm = max(g for (_, m, _, g) in C.blk if m); S = C.S; fam = []; h = C.n1-C.n0 or 1; stat = []
    for Q, ((B, m, s, g), bl) in enumerate(zip(C.blk, R.bern(q))):
        if not m: continue
        hh = B['h']; l = B['l'][s:]; lm = max(l); ex = S+B['e']-g-2*lm; assert ex >= 0; E = pscale(pmul((0,)*ex+(1,), (-C.n0, 1) if B['z'] else (1,)), h**(gm-g)); Bs = [[[int(x*den) for x in r] for r in A] for A in bl]; assert all(Fr(x*den).denominator == 1 for A in bl for r in A for x in r); Ts = []
        for r, A in enumerate(Bs):
            T, p = transform(A, [{i-s: c for i, c in v.items()} for v in C.fidx.get((Q, r), ())]); Ts.append(T); stat.append((p, B['f'], st(B['mu']), r))
        fam.append(dict(kind=B['f'], marks=hh, summed=bool(B['sum']), shape=list(B['mu']), c=B['c'], kernel=bool(B['ker']), E=list(E), feats=[dict(pat=list(p), terms=[[c, list(x)] for c, x in t]) for p, t in B['F']], w=[lm-x for x in l], B=[[r[:i+1] for i, r in enumerate(A)] for A in Bs], T=[[r[:i+1] for i, r in enumerate(T)] for T in Ts]))
    mb = lambda f: max(abs(x).bit_length() for F in fam for A in F[f] for r in A for x in r)
    out = dict(name=name, n0=C.n0, n1=C.n1, degree=gm, S=S, q=den*h**gm, cut=[a, b, k], families=fam, words=max(map(len, C.ws)), bits=dict(B=mb('B'), T=mb('T'))); json.dump(out, open(os.path.join(os.path.dirname(SCR), 's31_k2_pos_%s.json' % tag), 'w'), separators=(',', ':')); print(tag, 'families', len(fam), 'sizes', [len(F['w']) for F in fam], 'bits', out['bits'], 'q bits', out['q'].bit_length(), 'S', S, 'cut', C.cab, 'E', sorted({tuple(F['E']) for F in fam}, key=len)[-1], 'T precision max', max(stat))
if __name__ == '__main__':
    if 'U' in sys.argv: export('uniform_2_37', 'cert_u2', FACE_U, 'k = 2, 2 <= n <= 37')
    if 'P' in sys.argv: export('point_38', 'cert_p38s', (), 'k = 2, n = 38')
