"""Exact point certificate at n = 38 with small integers: particular solution of the integer system + nearest plane in the LLL-reduced null lattice.
 inputs: null.pkl (column elimination), null_lll.pkl (reduced basis), hp38.pkl (centre, refined).   usage: p,p,..."""
import sys; from s31_k2_pos_round import *; from s31_k2_pos_lat import TWO
t0 = time.time(); cab, Z, x = pickle.load(open(SCR+r'\hp38.pkl', 'rb')); cab1, piv, _, U, _ = pickle.load(open(SCR+r'\null.pkl', 'rb')); L = pickle.load(open(SCR+r'\null_lll.pkl', 'rb')); assert cab == cab1
C = Cert(38, drops('p'), cab=cab); R = Rounder(C); n = C.nv; rows = [(r, b) for r, b, _, _ in C.rows]
assert all(sum(c*l[v] for v, c in r.items()) == 0 for r, _ in rows for l in L)
W = []                                    # rows restricted to the pivot columns: E U_p
for i, p in piv: W.append(U[p])
byrow = {}; y = []
def ev(r, d): return sum(c*d[v] for v, c in r.items() if v in d)
part = [Fr(0)]*n
for (i, p), d in zip(piv, W):
    r, b = rows[i]; t = (b-sum(c*part[v] for v, c in r.items()))/Fr(ev(r, d))
    if t:
        for v, c in d.items(): part[v] += t*c
assert all(sum(c*part[v] for v, c in r.items()) == b for r, b in rows); den = 1
for v in part: den = lcm(den, v.denominator)
D0 = den >> v2(den); print('particular solution: denominator 2^%d*%d' % (v2(den), D0), '%.0fs' % (time.time()-t0), flush=True)
L.sort(key=lambda l: sum(c*c for c in l)); F = np.array([[float(c) for c in l] for l in L]); nr = np.linalg.norm(F, axis=1); Q, T = np.linalg.qr((F/nr[:, None]).T); G = np.array(L, dtype=object); print('GS log2 range', np.log2(abs(np.diag(T))*nr).round(1)[[0, 40, 80, 120, 154]], 'cond %.1e' % np.linalg.cond(T))
for p in map(int, sys.argv[1].split(',')):
    De = D0 << p
    if any((v*De).denominator != 1 for v in part): print('p', p, 'too small'); continue
    w = np.array([int(v*De) for v in part], dtype=object); tz = np.array([round(v*De) for v in Z], dtype=object)
    for it in range(200):                 # exact reduction with float coefficients
        r = tz-w; m = max(map(abs, r)); s = max(0, int(m).bit_length()-200); rf = np.array([float(int(a) >> s) for a in r]); t = np.linalg.solve(T, Q.T@rf)/nr; tt = [round(a)*(1 << s) if abs(a) < 2**52 or s == 0 else int(a)*(1 << s) for a in t]
        if not any(tt): break
        w = w+np.array(tt, dtype=object)@G
        if s == 0 and max(map(abs, tt)) < 2: break
    r = np.array([float(a) for a in tz-w]); cc = Q.T@r
    for k in range(len(L)-1, -1, -1):     # nearest plane
        t = round(cc[k]/(T[k, k]*nr[k]))
        if t: cc -= t*T[:, k]*nr[k]; w = w+t*G[k]
    q = [Fr(int(a), De) for a in w]; assert all(sum(c*q[v] for v, c in r_.items()) == b for r_, b in rows); bad, dn, bits = check(C, R, q); print('p', p, 'den 2^%d*%d' % (v2(dn), dn >> v2(dn)), 'bits', bits, 'deviation %.1e' % max(abs(float(a-b)) for a, b in zip(q, Z)), 'bad', len(bad), bad[:4], '%.0fs' % (time.time()-t0), flush=True)
    if not bad: pickle.dump(dict(n1=38, drop=drops('p'), cab=cab, p=p, q=q, x=x), open(SCR+r'\cert_p38s.pkl', 'wb')); break
