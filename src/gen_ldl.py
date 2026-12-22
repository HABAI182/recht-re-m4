"""Rescaled LDL^T data: G_ij = sum_r w_r * N_ir * N_jr, w_r >= 0 rational, N integer polynomials in s = n-4."""
import json, sympy as sp
n, s = sp.symbols('n s')
D = json.load(open('workspace/ldlt_exact.json'))
def data(key):
    b = D[key]; m = len(b['types']); perm = b['perm']; rk = b['rank']; W = []; N = []
    for r in range(rk):
        col = [sp.cancel(sp.sympify(b['L'][i][r]).subs(n, s + 4)) for i in range(m)]
        E = sp.Integer(1)
        for c in col: E = sp.lcm(E, sp.fraction(c)[1])
        d = sp.sympify(b['D'][r]).subs(n, s + 4)
        W.append(sp.factor(sp.cancel(d / E**2)))
        v = [0]*m
        for i in range(m): v[perm[i]] = sp.expand(sp.cancel(col[i]*E))
        N.append(v)
    return m, W, N
if __name__ == '__main__':
    for k in D:
        if k[0] == '_' or 'sym2' in k: continue
        m, W, N = data(k); print(k)
        for w, v in zip(W, N): print('  w =', w); print('    N =', [str(x) for x in v])
