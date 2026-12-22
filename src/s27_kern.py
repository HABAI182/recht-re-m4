"""Kernel form of the Level 3 certificate and its elimination (generic scalars: float vectors or exact polynomials).
n(n-1) - W = sum K0 u*v + sum_k KA u*A_k v + sum KT u*(n^2-T)v + sum KP u*(c n-P)v ;  |u|,|v| <= 3, 2, 1, 2.
Free kernel values: KT, KP(u,v), KA(u,v) with u,v nonempty, K0(u,v) nonempty and not a pivot.  All other values are determined:
 (i) K0, KA, KP annihilate the scalar point A = 1:  K(v,()) = - sum_{u != ()} K(u,v);   (ii) sum KT = (n-1)/n;   (iii) the coefficient of each word of length >= 2 fixes one central K0 value."""
import sys; sys.path.insert(0, r'D:\AutoMath\recht_re4\src')
K = 'k'; DEG = {'S0': 3, 'Ak': 2, 'T': 1, 'P': 2}
def jpat(u, v):
    d = {}; f = lambda x: x if x == K else d.setdefault(x, len(d)); a = tuple(f(x) for x in u); return a, tuple(f(x) for x in v)
def key(u, v): return min(jpat(u, v), jpat(v, u), key=lambda z: (len(z[0]), repr(z)))
def pats(L, marked=False):
    def rec(w, k):
        if len(w) == L: yield tuple(w); return
        for x in range(k+1): yield from rec(w+[x], max(k, x+1))
        if marked: yield from rec(w+[K], k)
    return list(rec([], 0))
def allkeys(fam):
    D = DEG[fam]; mk = fam == 'Ak'; S = set()
    for L in range(2*D+1):
        for w in pats(L, mk):
            for i in range(L+1):
                if max(i, L-i) <= D: S.add(key(w[:i][::-1], w[i:]))
    return sorted(S, key=repr)
def nlet(q): return len(set(q[0]+q[1])-{K})
def extend(lab, maxlen, marked):
    """words over the labels lab plus fresh letters: (word, number of fresh letters)"""
    out = []
    def rec(w, fr):
        out.append((tuple(w), fr))
        if len(w) == maxlen: return
        for x in list(lab)+([K] if marked else [])+['z%d' % j for j in range(fr)]: rec(w+[x], fr)
        rec(w+['z%d' % fr], fr+1)
    rec([], 0); return out
def reps(fam): return [w for L in range(DEG[fam]+1) for w in pats(L, fam == 'Ak')]
def splits(w):
    """occurrences in the coefficient of w: (family, key, coefficient tag)"""
    L = len(w); r = lambda i: w[:i][::-1]; out = []
    for i in range(L+1):
        m = max(i, L-i)
        if m <= 3: out.append(('S0', key(r(i), w[i:]), 'one'))
        if m <= 1: out.append(('T', key(r(i), w[i:]), 'n2'))
        if m <= 2: out.append(('P', key(r(i), w[i:]), 'cn'))
        if i <= 1 and 0 <= L-i-4 <= 1 and w[i] == w[i+3] and w[i+1] == w[i+2]: out.append(('T', key(r(i), w[i+4:]), 'neg'))
        if i <= 2 and 0 <= L-i-2 <= 2 and w[i] == w[i+1]: out.append(('P', key(r(i), w[i+2:]), 'neg'))
        if i <= 2 and 0 <= L-i-1 <= 2: f = lambda x: K if x == w[i] else x; out.append(('Ak', key([f(x) for x in r(i)], [f(x) for x in w[i+1:]]), 'one'))
    return out
def pivots():
    """word -> pivot K0 key, for one word of each reversal class, length >= 2"""
    piv = {}
    for L in range(6, 1, -1):
        for w in pats(L):
            i = L//2; q = key(w[:i][::-1], w[i:])
            if L % 2: q = min(q, key(w[:L-i][::-1], w[L-i:]), key=repr)
            piv.setdefault(q, w)
    return {w: q for q, w in piv.items()}
PIV = pivots(); KEYS = {f: allkeys(f) for f in DEG}; PV = set(PIV.values())
def isfree(f, q): return (f == 'T' and q != ((), ())) or (f in ('P', 'Ak') and () not in q) or (f == 'S0' and () not in q and q not in PV)
def freekeys(useP=True): return [(f, q) for f in ('T', 'P', 'Ak', 'S0') for q in KEYS[f] if isfree(f, q) and (useP or f != 'P')]
def eliminate(KK, sc, zero, tnorm, target0, targetW):
    """KK[f][key] holds free values; sc = dict(one, n2, cn, neg) and sc['ff'](base, m) = (n-base)(n-base-1)..(m factors), scalars multiply values.  Fills in the rest."""
    fall = sc['ff']; cache = {}
    def null(f, v):
        lab = sorted(set(v)-{K}); mk = f == 'Ak'
        if (f, v) not in cache:
            c = {}
            for u, fr in extend(lab, DEG[f], mk):
                if u: q = (key(u, v), fr); c[q] = c.get(q, 0)+1
            cache[f, v] = c
        s = zero
        for (q, fr), m in cache[f, v].items(): s = s-KK[f][q]*(fall(len(lab)+mk, fr)*m)
        return s
    for f in ('Ak', 'P'):
        if f in KK:
            for v in sorted(reps(f), key=lambda v: -len(v)): KK[f][key((), v)] = null(f, v)
    KT = KK['T']; s = zero                    # sum_{u,v} KT = tnorm
    for q in KEYS['T']:
        if q != ((), ()): s = s+KT[q]*(fall(0, nlet(q))*(2 if q[0] == () else 1))
    KT[(), ()] = tnorm-s; K0 = KK['S0']; bylen = {}
    for w, q in PIV.items(): bylen.setdefault(len(w), []).append((w, q))
    for L in range(6, -1, -1):
        if L <= 3:
            for v in pats(L): K0[key((), v)] = null('S0', v)
        for w, q in bylen.get(L, []):
            s = targetW if w == (0, 1, 1, 0) else zero; m = 0
            for f, k, tag in splits(w):
                if f == 'S0' and k == q: m += 1
                elif f in KK: s = s-KK[f][k]*sc[tag]
            K0[q] = s*sc['inv'][m]
    return KK
def residual(w, KK, sc, zero):
    s = zero
    for f, k, tag in splits(w):
        if f in KK: s = s+KK[f][k]*sc[tag]
    return s
if __name__ == '__main__':
    print({f: len(KEYS[f]) for f in DEG}, 'pivots', len(PIV), 'free', len(freekeys()), 'without P', len(freekeys(False)))
    from fractions import Fraction as F; import random; from s24_k2_pairblocks import pff; from ncsos_lib import pev
    random.seed(1); n = 7; c = F(3, 2); KK = {f: {} for f in DEG}
    for f, q in freekeys(): KK[f][q] = F(random.randint(-9, 9))
    sc = dict(one=1, n2=n*n, cn=c*n, neg=-1, ff=lambda b, m: pev(pff(b, m), n), inv={1: F(1), 2: F(1, 2)}); eliminate(KK, sc, F(0), F(n-1, n), F(n*(n-1)), F(-1))
    print('nonzero residuals', [w for L in range(7) for w in pats(L) if residual(w, KK, sc, F(0)) != (n*(n-1) if L == 0 else -1 if w == (0, 1, 1, 0) else 0)])
