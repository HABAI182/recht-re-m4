"""float Level 4 solution -> exact certificate in kernel form.  usage: n solution.pkl [bits]
n(n-1) - W = sum K0(u,v) u*v + sum_k K_A(u,v;k) u* A_k v + sum K_T(u,v) u*(n^2-T)v + sum K_P(u,v) u*(c n-P)v,  W = sum_{a != b} A_b A_a^2 A_b,
u, v words of length <= 4 / 3 / 2 / 3, all kernels S_n-invariant.  K0, K_A, K_P annihilate the scalar point A = 1."""
import sys, json, pickle, time, glob
from collections import defaultdict
from s24_k2_pairblocks import *
from s24_k2_cert38 import up
from cert_lib import ldl
import numpy as np
def load(D, mk): return {mu: (B, M) for f in glob.glob(DIR+r'\pb_%d_%d_*.pkl' % (D, mk)) for mu, B, M in [pickle.load(open(f, 'rb'))]}
def words_over(labels, maxlen, N, marked):
    """(word, multiplicity) over given labels plus fresh interchangeable letters, all lengths <= maxlen"""
    out = []
    def rec(w, fr, m):
        out.append((tuple(w), m))
        if len(w) == maxlen: return
        for x in list(labels)+([K] if marked else [])+['z%d' % j for j in range(fr)]: rec(w+[x], fr, m)
        r = N-len(labels)-fr
        if r > 0: rec(w+['z%d' % fr], fr+1, m*r)
    rec([], 0, 1); return out
DEG = {'S0': 4, 'Ak': 3, 'T': 2, 'P': 3}
def nullrow(Kn, name, v, n):
    """- sum_{u != empty} K(u,v)"""
    mk = name == 'Ak'; lab = sorted(set(v)-{K}); return -sum(m*Kn[key(u, v)] for u, m in words_over(lab, DEG[name], n-mk, mk) if u)
def coeff(w, KK, n, c):
    s = Fr(0); L = len(w); r = lambda i: tuple(reversed(w[:i]))
    for i in range(L+1):
        if max(i, L-i) <= 4: s += KK['S0'][key(r(i), w[i:])]
        if max(i, L-i) <= 2: s += n*n*KK['T'][key(r(i), w[i:])]
        if max(i, L-i) <= 3: s += c*n*KK['P'][key(r(i), w[i:])]
        if i <= 2 and 0 <= L-i-4 <= 2 and w[i] == w[i+3] and w[i+1] == w[i+2]: s -= KK['T'][key(r(i), w[i+4:])]
        if i <= 3 and 0 <= L-i-2 <= 3 and w[i] == w[i+1]: s -= KK['P'][key(r(i), w[i+2:])]
        if i <= 3 and 0 <= L-i-1 <= 3: f = lambda x: K if x == w[i] else x; s += KK['Ak'][key([f(x) for x in r(i)], [f(x) for x in w[i+1:]])]
    return s
def pats(L):
    def rec(w, k):
        if len(w) == L: yield tuple(w); return
        for x in range(k+1): yield from rec(w+[x], max(k, x+1))
    yield from rec([], 0)
def main(n, f, bits):
    t0 = time.time(); _, spec, sa, t, G, _ = pickle.load(open(f, 'rb')); blk0, blk, tgt, info = pickle.load(open(DIR+r'\exact_%d_%s.pkl' % (n, spec), 'rb')); assert spec == '4p'; c = up(n)
    PB = {'S0': load(4, 0), 'Ak': load(3, 1)}; PB['T'] = PB['P'] = PB['S0']; print('float margin', t, sa, 'loaded %.0fs' % (time.time()-t0), flush=True); KF = {k: {} for k in DEG}; NM = {'()': ()}
    for b, ((name, X, B, _), g) in enumerate(zip(blk0, G)):
        fam, sh = name.split('_'); mu = () if sh == '0' else tuple(map(int, sh)); BB, M = PB[fam][mu]; pos = [BB.index(x) for x in B]
        if b in info:                                        # undo the quotient by the scalar-point vector
            v, I, cc = info[b]; C = np.zeros((len(I), len(v))); C[range(len(I)), I] = 1; C[:, 0] = [-float(cc[i]) for i in I]; g = C.T@g@C
        D = KF[fam]
        for i in range(len(B)):
            for j in range(i, len(B)):
                x = g[i, j]*(1 if i == j else 2)
                p, q = sorted((pos[i], pos[j]))
                for pt, pl in M[p, q].items(): D[pt] = D.get(pt, 0.)+x*pev(pl, n)
    KX = {}
    for fam, D in KF.items():
        N = n-(fam == 'Ak'); KX[fam] = defaultdict(Fr)
        for pt, x in D.items():
            sym = 1 if jpat(*pt) == jpat(pt[1], pt[0]) else 2; y = x/ff(N, len(set(pt[0]+pt[1])-{K}))/sym/(n if fam == 'Ak' else 1); KX[fam][pt] = Fr(round(Fr(y)*2**bits), 2**bits)
    print('kernel values', {k: len(v) for k, v in KX.items()}, '%.0fs' % (time.time()-t0), flush=True)
    for fam in ('Ak', 'P'):                                  # exact annihilation of the scalar point; keys with an empty word, longest first
        for pt in sorted((p for p in KX[fam] if () in p), key=lambda p: -len(p[0]+p[1])): KX[fam][pt] = nullrow(KX[fam], fam, pt[1] if pt[0] == () else pt[0], n)
    ws = words_over([], 2, n, False); tot = sum(m*KX['T'][key(u, v)]*m2 for u, m in ((rgs(u), m) for u, m in ws) for v, m2 in words_over(sorted(set(u)), 2, n, False)); KX['T'][key((), ())] += Fr(n-1, n)-tot; print('T normalisation shift %.1e' % float(Fr(n-1, n)-tot))
    big = 0.
    for L in range(8, -1, -1):
        if L <= 4:
            for w in {rgs(p) for p in pats(L)}: KX['S0'][key((), w)] = nullrow(KX['S0'], 'S0', w, n)
        for w in pats(L):
            r = (n*(n-1) if L == 0 else -1 if w == (0, 1, 1, 0) else 0)-coeff(w, KX, n, c)
            if L < 2: assert r == 0, (L, w, float(r)); continue
            if r == 0: continue
            i = L//2; q = key(tuple(reversed(w[:i])), w[i:]); q2 = key(tuple(reversed(w[:L-i])), w[L-i:]); big = max(big, abs(float(r))*n**(len(set(w)))); 
            if L % 2 == 0: KX['S0'][q] += r
            elif q == q2: KX['S0'][q] += r/2
            else: KX['S0'][q] += r/2; KX['S0'][q2] += r/2
        print('length', L, 'done, largest residual*orbit %.2e' % big, '%.0fs' % (time.time()-t0), flush=True)
    good = True; low = {}
    for fam in DEG:
        for mu, (BB, M) in PB[fam].items():
            I = [i for i, (w, _) in enumerate(BB) if len(w) <= DEG[fam]]
            if not I: continue
            H = [[sum(pev(pl, n)*KX[fam][pt] for pt, pl in M[min(i, j), max(i, j)].items()) for j in I] for i in I]
            if mu == () and fam != 'T': assert all(sum(r) == 0 for r in H) and BB[I[0]][0] == (); H = [r[1:] for r in H[1:]]
            d = [float(H[i][i]) for i in range(len(H))]; p = ldl(H); ok = p is not None and min(p) > 0; good &= ok; e = np.linalg.eigvalsh(np.array([[float(H[i][j])/(d[i]*d[j])**.5 for j in range(len(H))] for i in range(len(H))]))[0] if min(d) > 0 else -9; low[fam, mu] = float(e)
            if not ok: print('NOT PD', fam, mu, 'scaled min eig %.2e' % e)
    print('identity exact on all words, all blocks PD:', good, 'smallest scaled eig %.2e' % min(low.values()), '%.0fs' % (time.time()-t0), flush=True)
    if good: json.dump(dict(k=2, n=n, c=str(c), statement=__doc__.split('\n', 1)[1], kernels={f: [[list(p[0]), list(p[1]), str(x)] for p, x in D.items()] for f, D in KX.items()}), open(r'D:\AutoMath\recht_re4\workspace\s24_k2_cert_n%d.json' % n, 'w')); print('WRITTEN')
    return good
if __name__ == '__main__': sys.exit(0 if main(int(sys.argv[1]), sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 100) else 1)
