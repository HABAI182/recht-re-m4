"""INDEPENDENT verifier (no import from the generator). (k=2 weak variance) (copy of wv_verify_cert.py plus the multiplier c n - P) Reads s16_k2_cutcert_n{n}.json, checks with Fractions only:
 (1) for every word w of length<=7 (one per S_n-pattern, NO reversal reduction on the certificate side except final averaging w~w^rev),
     the coefficient of w in  (1/|S_n|) sum_sigma sigma.[ sum_blocks sum_pq G_pq F_p^* X F_q ]  equals that of n(n-1) - sum_{a!=b} A_b A_a^2 A_b; multipliers: 1 (S0), A_k (Ak), n^2-T (T)
 (2) Gram matrices symmetric, PSD: Gaussian elimination with positive pivots (after deleting the stated kernel index)."""
import sys, json, time
from fractions import Fraction as Fr
from itertools import permutations
t0 = time.time(); path = sys.argv[1]; C = json.load(open(path)); n = C['n']; eps = 0; CC = Fr(C['c']); assert 2*CC*CC >= 1 and (2*CC*CC-1)**2 >= n   # c^2 >= (sqrt n+1)/2
MU = {'0': (), '1': (1,), '2': (2,), '11': (1, 1), '3': (3,), '21': (2, 1), '111': (1, 1, 1)}
# columns of the test tableau: explicit list (written by hand): first row 1..; lower rows
COLS = {'0': [], '1': [(1, 2)], '2': [(1, 3), (2, 4)], '11': [(1, 2, 3)], '3': [(1, 4), (2, 5), (3, 6)], '21': [(1, 3, 5), (2, 4)], '111': [(1, 2, 3, 4)]}
LOW = {'0': [], '1': [[2]], '2': [[3, 4]], '11': [[2], [3]], '3': [[4, 5, 6]], '21': [[3, 4], [5]], '111': [[2], [3], [4]]}
def parity(p): return -1 if sum(p[i] > p[j] for i in range(len(p)) for j in range(i+1, len(p))) % 2 else 1
def pat(w):
    m = []; 
    for x in w:
        if x not in m: m.append(x)
    return tuple(m.index(x) for x in w)
def value(word, S, lam, u):
    """coefficient of the concrete word u (labels 1.., 'k') in F_(word,S)"""
    m = {}
    if len(u) != len(word): return 0
    for s, x in zip(word, u):
        if (s == 'k') != (x == 'k'): return 0
        if s == 'k': continue
        if m.setdefault(s, x) != x: return 0
    if len(set(m.values())) != len(m): return 0
    want = [sorted(m[s] for s in r) for r in S]; tot = 0
    def go(i, g, sg):
        nonlocal tot
        if i == len(COLS[lam]):
            # phi(sigma T): slots of row r must carry exactly the labels sigma(row r)
            tot += sg*all(sorted(g[x] for x in L) == w for L, w in zip(LOW[lam], want)); return
        c = COLS[lam][i]
        for q in permutations(range(len(c))): h = dict(g); h.update({c[a]: c[q[a]] for a in range(len(c))}); go(i+1, h, sg*parity(q))
    go(0, {}, 1); return tot
from functools import lru_cache
SUP = 6   # labels occurring in tableaux are <=6; everything larger is 'inert'
blocks = {b['name']: b for b in C['blocks']}
def kern(X, u, v):
    """K_X(u,v) = sum_blocks sum_pq G_pq * average over S_N of F_p[g u] F_q[g v] ;  letters other than 'k' are abstract"""
    N = n-1 if X == 'Ak' else n; let = [x for x in dict.fromkeys(u+v) if x != 'k']; tot = Fr(0); cnt = 1
    for j in range(len(let)): cnt *= N-j
    if cnt <= 0: return Fr(0)
    for name, b in blocks.items():
        if b['X'] != X: continue
        lam = name.split('_')[1]; pu, pv = pat2(u), pat2(v)
        I = [i for i, (w, S) in enumerate(b['basis']) if pat2(tuple(w)) == pu]; J = [i for i, (w, S) in enumerate(b['basis']) if pat2(tuple(w)) == pv]
        if not I or not J: continue
        # number of labels used by the tableau
        used = max([x for c in COLS[lam] for x in c], default=0); acc = {}
        for g, mult in images(len(let), used, N):
            m = dict(zip(let, g)); gu = tuple('k' if x == 'k' else m[x] for x in u); gv = tuple('k' if x == 'k' else m[x] for x in v)
            a = VAL(name, lam, gu, tuple(I)); 
            if not any(a): continue
            c = VAL(name, lam, gv, tuple(J))
            for i, x in zip(I, a):
                if x:
                    for j, y in zip(J, c):
                        if y: acc[(i, j)] = acc.get((i, j), 0)+mult*x*y
        gc = GCOL[lam]
        for (i, j), z in acc.items():
            if z: tot += GR[name][i][j]*Fr(z, cnt*gc)
    return tot
def pat2(w):
    m = []; r = []
    for x in w:
        if x == 'k': r.append('k'); continue
        if x not in m: m.append(x)
        r.append(m.index(x))
    return tuple(r)
@lru_cache(None)
def images(t, used, N):
    """injective maps of t letters into {1..N}; labels > used are interchangeable: represented by used+1.. in first-occurrence order with multiplicity"""
    out = []
    def rec(i, g, inert, mult):
        if i == t: out.append((tuple(g), mult)); return
        for x in range(1, min(used, N)+1):
            if x not in g: rec(i+1, g+[x], inert, mult)
        f = N-used-inert
        if f > 0: rec(i+1, g+[100+inert], inert+1, mult*f)
    rec(0, [], 0, 1); return out
@lru_cache(None)
def VAL(name, lam, u, I): return tuple(value(tuple(blocks[name]['basis'][i][0]), blocks[name]['basis'][i][1], lam, u) for i in I)
GCOL = {l: 1 for l in COLS}
for l, c in COLS.items():
    for col in c:
        for q in range(2, len(col)+1): GCOL[l] *= q
GR = {k: [[Fr(x) for x in r] for r in b['gram']] for k, b in blocks.items()}
def coeff(w):
    """coefficient of the word w (letters 0..) in the averaged right-hand side"""
    s = Fr(0); L = len(w)
    for i in range(L+1):
        if i <= 3 and L-i <= 3: s += kern('1', tuple(reversed(w[:i])), w[i:])
        if i <= 1 and L-i <= 1: s += n*n*kern('n^2-T', tuple(reversed(w[:i])), w[i:])
        if i <= 1 and 0 <= L-i-4 <= 1 and w[i] == w[i+3] and w[i+1] == w[i+2]: s -= kern('n^2-T', tuple(reversed(w[:i])), w[i+4:])
        if i <= 2 and L-i <= 2: s += CC*n*kern('cn-P', tuple(reversed(w[:i])), w[i:])
        if i <= 2 and 0 <= L-i-2 <= 2 and w[i] == w[i+1]: s -= kern('cn-P', tuple(reversed(w[:i])), w[i+2:])
        if i < L and i <= 2 and L-i-1 <= 2:
            u, x, v = tuple(reversed(w[:i])), w[i], w[i+1:]
            s += Fr(1, n)*kern('Ak', tuple('k' if y == x else y for y in u), tuple('k' if y == x else y for y in v))
    return s
def words(L):
    def rec(w, k):
        if len(w) == L: yield tuple(w); return
        for c in range(min(k+1, n)): yield from rec(w+[c], max(k, c+1))
    yield from rec([], 0)
memo = {}; bad = 0; tot = 0
for L in range(7):
    for w in words(L):
        if w in memo: continue
        r = pat(w[::-1]); memo[w] = coeff(w)
        if r not in memo: memo[r] = coeff(r)
        # certificate normalisation: orbit MEAN functional m(pi); coefficient per word = target/(number of words in the orbit)
        assert memo[w] == memo[r]     # the right-hand side is self-adjoint
        k = len(set(w)); orb = 1
        for j in range(k): orb *= n-j
        val = (memo[w]+memo[r])/2*orb; want = Fr(n*(n-1)) if L == 0 else (Fr(-n*(n-1)) if w == (0, 1, 1, 0) else Fr(0)); tot += 1; bad += val != want
print(path.split('s16_k2_cutcert')[-1], 'identity checked on', tot, 'patterns up to reversal (both orientations computed and equal), wrong:', bad, '%.1fs' % (time.time()-t0), flush=True)
okp = True
for name, G in GR.items():
    k = len(G); okp &= all(G[i][j] == G[j][i] for i in range(k) for j in range(k)); idx = list(range(k))
    if name in C['kernel']:
        v = [Fr(x) for x in C['kernel'][name]]; okp &= all(sum(x*y for x, y in zip(r, v)) == 0 for r in G); q = 0; okp &= v[q] != 0; idx.remove(q)
    M = [[G[i][j] for j in idx] for i in idx]; m = len(idx)
    for p in range(m):
        if M[p][p] <= 0: okp = False; print('bad pivot', name, p); break
        for i in range(p+1, m):
            q = M[i][p]/M[p][p]
            if q: M[i] = [x-q*y for x, y in zip(M[i], M[p])]
print(path.split('s16_k2_cutcert')[-1], 'all Gram matrices PSD:', okp, 'VERIFIED' if okp and not bad else 'FAILED', '%.1fs' % (time.time()-t0)); sys.exit(0 if okp and not bad else 1)
