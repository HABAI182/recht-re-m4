"""k = 3 positive side: float level-4 solution and exact kernel-form certificate.   usage: n seconds
(n)_3 - D = sum K0(u,v) u*v + sum_k K_A(u,v;k) u* A_k v + sum K_R(u,v) u*(n^3 - R)v,  |u|,|v| <= 4, 3, 1;
D = sum over distinct a,b,c of A_c A_b A_a^2 A_b A_c, R the same sum over all a,b,c. Kernels are S_n-invariant; K0, K_A annihilate the scalar point A = 1.
Needs the block tables workspace/scratch/s24/pb_*.pkl and workspace/blocks_wv_L4.pkl (read only)."""
import os, sys, json, time
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1'); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ncsos_lib as NL
_o = NL.middle_terms; NL.middle_terms = lambda X: [(1, ()), (-1, ('m0', 'm1', 'm2', 'm2', 'm1', 'm0'))] if X == '1-R' else _o(X)
from collections import defaultdict
from s24_k2_pairblocks import *
from s24_k2_round38 import load, words_over, pats
from s24_k2_l4 import solve
from m6_exact_cert import quotient
from cert_lib import ldl
import numpy as np
DEG = {'S0': 4, 'Ak': 3, 'R': 1}
def nullrow(Kn, name, v, n): mk = name == 'Ak'; lab = sorted(set(v)-{K}); return -sum(m*Kn[key(u, v)] for u, m in words_over(lab, DEG[name], n-mk, mk) if u)
def coeff(w, KK, n):
    s = Fr(0); L = len(w); r = lambda i: tuple(reversed(w[:i]))
    for i in range(L+1):
        if max(i, L-i) <= 4: s += KK['S0'][key(r(i), w[i:])]
        if max(i, L-i) <= 1: s += n**3*KK['R'][key(r(i), w[i:])]
        if i <= 1 and 0 <= L-i-6 <= 1 and w[i:i+3] == w[i+3:i+6][::-1]: s -= KK['R'][key(r(i), w[i+6:])]
        if i <= 3 and 0 <= L-i-1 <= 3: f = lambda x: K if x == w[i] else x; s += KK['Ak'][key([f(x) for x in r(i)], [f(x) for x in w[i+1:]])]
    return s
def main(n, TL, bits=100):
    t0 = time.time(); blk0 = []; nt = n*(n-1)*(n-2)
    for nm, X, B, E in at_n([b for b in cached('wv_L4', None) if b[1] in ('1', 'Ak')]+build([('R', '1-R', 1, False)]), n):
        if X == '1-R': E = [[{p: c*(n**3 if len(p) == len(B[i][0])+len(B[j][0]) else 1) for p, c in E[i][j].items()} for j in range(len(B))] for i in range(len(B))]
        blk0.append((nm, X, B, E))
    tgt = {(): nt, (0, 1, 2, 2, 1, 0): -nt}; blk = blk0; info = {}
    for nm, sh in (('S0_0', 0), ('Ak_0', 1)): b = [x[0] for x in blk].index(nm); v = [Fr(ff(n-sh, len(set(w)-{K}))) for w, _ in blk[b][2]]; blk, I, cc = quotient(blk, b, v, 0); info[b] = (v, I, cc)
    P = sorted({p for _, _, _, E in blk for R in E for d in R for p in d} | set(tgt), key=lambda p: (len(p), p)); ix = {p: i for i, p in enumerate(P)}; num = []
    for nm, X, B, E in blk:
        T = [(i, j, ix[p], float(c)) for j in range(len(B)) for i in range(j+1) for p, c in E[i][j].items()]; a = list(zip(*T)); num.append((nm, len(B), np.array(a[0]), np.array(a[1]), np.array(a[2]), np.array(a[3])))
    best = None
    for a in ((0, 0), (.5, 0), (.25, 0), (.75, 0)):
        if time.time()-t0 > TL: break
        sc = lambda p: float(n)**(-a[0]*(len(set(p))-len(p)/2)); t, G, st, ob, _ = solve(n, P, num, {ix[p]: float(c) for p, c in tgt.items()}, sc, 1e-9, TL); print(n, a, 't=%.3e' % t, st, '%.0fs' % (time.time()-t0), flush=True)
        if t > 0 and 'olved' in st: best = (t, G); 
        if best and exact(n, nt, blk0, info, best[1], bits, t0): return True
    return False
def exact(n, nt, blk0, info, G, bits, t0):
    PB = {'S0': load(4, 0), 'Ak': load(3, 1)}; PB['R'] = PB['S0']; KF = {k: {} for k in DEG}
    for b, ((name, X, B, _), g) in enumerate(zip(blk0, G)):
        fam, sh = name.split('_'); mu = () if sh == '0' else tuple(map(int, sh)); BB, M = PB[fam][mu]; pos = [BB.index(x) for x in B]
        if b in info: v, I, cc = info[b]; C = np.zeros((len(I), len(v))); C[range(len(I)), I] = 1; C[:, 0] = [-float(cc[i]) for i in I]; g = C.T@g@C
        D = KF[fam]
        for i in range(len(B)):
            for j in range(i, len(B)):
                x = g[i, j]*(1 if i == j else 2); p, q = sorted((pos[i], pos[j]))
                for pt, pl in M[p, q].items(): D[pt] = D.get(pt, 0.)+x*pev(pl, n)
    KX = {}
    for fam, D in KF.items():
        N = n-(fam == 'Ak'); KX[fam] = defaultdict(Fr)
        for pt, x in D.items():
            if len(set(pt[0]+pt[1])-{K}) > N: continue
            sym = 1 if jpat(*pt) == jpat(pt[1], pt[0]) else 2; KX[fam][pt] = Fr(round(Fr(x/ff(N, len(set(pt[0]+pt[1])-{K}))/sym/(n if fam == 'Ak' else 1))*2**bits), 2**bits)
    for pt in sorted((p for p in KX['Ak'] if () in p), key=lambda p: -len(p[0]+p[1])): KX['Ak'][pt] = nullrow(KX['Ak'], 'Ak', pt[1] if pt[0] == () else pt[0], n)
    ws = words_over([], 1, n, False); tot = sum(m*KX['R'][key(u, v)]*m2 for u, m in ((rgs(u), m) for u, m in ws) for v, m2 in words_over(sorted(set(u)), 1, n, False)); KX['R'][key((), ())] += Fr(nt, n**3)-tot
    for L in range(8, -1, -1):
        if L <= 4:
            for w in {rgs(p) for p in pats(L)}: KX['S0'][key((), w)] = nullrow(KX['S0'], 'S0', w, n)
        for w in pats(L):
            if len(set(w)) > n: continue
            r = (nt if L == 0 else -1 if w == (0, 1, 2, 2, 1, 0) else 0)-coeff(w, KX, n)
            if L < 2:
                if r: print('identity fails at length', L); return False
                continue
            if r == 0: continue
            i = L//2; q = key(tuple(reversed(w[:i])), w[i:]); q2 = key(tuple(reversed(w[:L-i])), w[L-i:])
            if L % 2 == 0: KX['S0'][q] += r
            elif q == q2: KX['S0'][q] += r/2
            else: KX['S0'][q] += r/2; KX['S0'][q2] += r/2
    good = True; low = []
    for fam in DEG:
        for mu, (BB, M) in PB[fam].items():
            I = [i for i, (w, _) in enumerate(BB) if len(w) <= DEG[fam]]
            if n < 8:
                I = [BB.index(x) for nm, _, B, _ in blk0 if nm == fam+'_'+(''.join(map(str, mu)) or '0') for x in B]
                if I: I = [I[j] for j in independent([BB[q] for q in I], mu, n-(fam == 'Ak'))]
            if not I: continue
            H = [[sum(pev(pl, n)*KX[fam][pt] for pt, pl in M[min(i, j), max(i, j)].items()) for j in I] for i in I]
            if mu == () and fam != 'R': assert all(sum(r) == 0 for r in H) and BB[I[0]][0] == (); H = [r[1:] for r in H[1:]]
            d = [float(H[i][i]) for i in range(len(H))]; e = np.linalg.eigvalsh(np.array([[float(H[i][j])/(d[i]*d[j])**.5 for j in range(len(H))] for i in range(len(H))]))[0] if min(d) > 0 else -9; low.append(((fam, mu), float(e)))
            if e <= 0: good = False; continue
            p = ldl(H); good &= p is not None and min(p) > 0
    print(n, 'exact identity on all words; all blocks PD:', good, 'smallest scaled eig', min(low, key=lambda z: z[1]), '%.0fs' % (time.time()-t0), flush=True)
    if good: json.dump(dict(k=3, n=n, statement=__doc__.split('\n', 1)[1], kernels={f: [[list(p[0]), list(p[1]), str(x)] for p, x in D.items()] for f, D in KX.items()}), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'workspace', 's32_k3_cert_n%d.json' % n), 'w')); print('WRITTEN', n)
    return good
if __name__ == '__main__': sys.exit(0 if main(int(sys.argv[1]), float(sys.argv[2])) else 1)
