"""Rescaled LDL^T data for m = 5: G_ij = sum_r w_r N_ri N_rj, w_r >= 0 rational, N integer polynomials in s = n-6."""
import json, sympy as sp
n, s = sp.symbols('n s')
D = json.load(open('workspace/m5_ldlt_exact.json'))
C = json.load(open('workspace/m5_certificate_exact.json'))['gram']
def data(sg, key):
    b = D[sg][key]; m = len(b['types']); perm = b['perm']; W = []; N = []
    for r in range(m):
        d = sp.sympify(b['D_full'][r]).subs(n, s + 6)
        if sp.cancel(d) == 0: continue
        col = [sp.cancel(sp.sympify(b['L_full'][i][r]).subs(n, s + 6)) for i in range(m)]
        E = sp.Integer(1)
        for c in col: E = sp.lcm(E, sp.fraction(c)[1])
        cof = sp.Integer(0)
        num = [sp.expand(sp.cancel(c * E)) for c in col]
        for c in num: cof = sp.gcd(cof, c)
        num = [sp.expand(sp.cancel(c / cof)) for c in num]
        W.append(sp.factor(sp.cancel(d * cof**2 / E**2)))
        v = [0] * m
        for i in range(m): v[perm[i]] = num[i]
        N.append(v)
    for i in range(m):
        for j in range(m):
            g = sp.sympify(C[sg][key]['gram'][i][j]).subs(n, s + 6)
            assert sp.cancel(g - sum(w * v[i] * v[j] for w, v in zip(W, N))) == 0
    for w in W:
        a, q = sp.fraction(w)
        for f in (a, q): assert all(c >= 0 for c in sp.Poly(sp.expand(f), s).all_coeffs()), w
    return m, W, N
if __name__ == '__main__':
    for sg in D:
        if sg[0] == '_': continue
        for k in D[sg]:
            if 'sym2' in k: print(sg, k, sp.factor(sp.sympify(D[sg][k]['D_full'][0]).subs(n, s + 6))); continue
            m, W, N = data(sg, k); print(sg, k)
            for w, v in zip(W, N): print('  w =', w); print('    N =', [str(x) for x in v])
