"""independent dense check of workspace/s16_k2_witness_n{n}_N{N}.json: rebuild every matrix, LDL^T of A and of mu I - T, value of W at psi, all exact"""
import sys, json, math, time; from fractions import Fraction as Fr; import numpy as np
t0 = time.time(); J = json.load(open(r'D:\AutoMath\recht_re4\workspace\s16_k2_witness_n%s_N%s.json' % tuple(sys.argv[1:3]))); m, d, n = J['m'], J['d'], J['n']; As = []
for b in range(m): As.append([[Fr(a)]+[Fr(be)+(Fr(g) if i == b else 0) for i in range(m)] for a, be, g in J['class1']])
for c in J['class2']: As.append([[Fr(a)]+[Fr(be)]*m for a, be in c])
D = math.lcm(*[z.denominator for V in As for r in V for z in r]); As = [np.array([[int(z*D) for z in r] for r in V], dtype=object) for V in As]; As = [V.T.dot(V) for V in As]; assert len(As) == n and all(a.shape == (d, d) for a in As)
A2 = [a.dot(a) for a in As]; P = sum(A2); T = sum(a.dot(P).dot(a) for a in As); Q = sum(a.dot(a) for a in A2); W = T-Q; mu = Fr(J['mu']); r = Fr(J['psi'].split('(')[1].split(')')[0])
def psd(M):
    X = [[Fr(int(z)) if not isinstance(z, Fr) else z for z in q] for q in M]
    for p in range(d):
        h = X[p][p]
        if h < 0 or (h == 0 and any(X[p][p:])): return False
        if h:
            for i in range(p+1, d):
                f = X[i][p]/h
                if f: X[i] = [u-f*v for u, v in zip(X[i], X[p])]
    return True
def psd_mod(M):                                     # fraction-free (Bareiss) for big entries
    X = [[int(z) for z in q] for q in M]; pr = 1
    for p in range(d):
        h = X[p][p]
        if h <= 0: return False
        for i in range(p+1, d):
            for j in range(p+1, d): X[i][j] = (X[i][j]*h-X[i][p]*X[p][j])//pr
        pr = h
    return True
k = mu.denominator; M = -k*T; 
for i in range(d): M[i, i] += mu.numerator*D**8
q = r.denominator; psi = np.array([q]+[r.numerator]*m, dtype=object); lhs = Fr(int(psi.dot(W).dot(psi)), int(psi.dot(psi))*D**8); f = [float(np.linalg.eigvalsh((X/D**8).astype(float))[-1]) for X in (W, T)]
res = dict(n=n, d=d, A_psd_LDLT=all(psd(As[i]) for i in (0, n-1)), muI_minus_T_positive_definite=psd_mod(M), exact_violation=lhs > (1-Fr(1, n))*mu, excess=float(lhs/mu-1+Fr(1, n)), float_ratio_minus_c=f[0]/f[1]-1+1/n, seconds=round(time.time()-t0, 1)); print(json.dumps(res))
