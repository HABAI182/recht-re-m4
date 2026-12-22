"""Independent exact verifier of workspace/s24_k2_cert_n38.json (standard library only, no project imports).  usage: [path] ; exit code 0 iff everything passes.
Claim: for PSD A_1..A_n with T = sum_{a,b} A_b A_a^2 A_b <= n^2 one has W = sum_{a != b} A_b A_a^2 A_b <= n(n-1).  By homogeneity this is the k = 2 inequality for this n and every d.
Certificate:  n(n-1) - W = sum K0(u,v) u*v + sum_k K_A(u,v;k) u*A_k v + sum K_T(u,v) u*(n^2-T)v + sum K_P(u,v) u*(c n-P)v,   P = sum A_a^2,
u, v = words in A_1..A_n of length <= 4, 3, 2, 3; the kernels are invariant under S_n (K_A: under the stabiliser of k, the letter 'k' marks A_k).
Lemma K (hand proof, refereed in step 17): lam_max(P)^2 <= ((sqrt n+1)/2) lam_max(T), so c n - P >= 0 once (2c^2-1)^2 >= n, 2c^2 >= 1.
Checks: (1) the cut constant; (2) the coefficient of every word of length <= 8 (one per S_n-pattern, both orientations);
(3) every kernel is PSD.  For (3): the words with j letters are the injective maps x of j slots into the N letters.  H_r = functions of r distinct letters with all marginals 0;
 the space of words is spanned by the images F_(w,i) f (x) = f(x_i1,..,x_ir), f in H_r, over patterns w and ordered r-subsets i of slots, r = 0..max.
 Take f(x) = prod_t ([x_t = 2t-1]-[x_t = 2t]).  Its translates under S_r (permuting arguments) are orthogonal, so f generates the regular representation of S_r, hence for each
 irreducible (N-r, nu) the vectors F_(w,i) f contain u (x) C^mult for one fixed u != 0.  So K >= 0 on level r iff the Gram matrix <F_(w,i) f, K F_(w',i') f> is >= 0 (Schur).  Dimension count is checked."""
import sys, os, json, time
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial
from concurrent.futures import ProcessPoolExecutor
DEG = {'S0': 4, 'Ak': 3, 'T': 2, 'P': 3}
def ff(a, b):
    r = 1
    for i in range(b): r *= a-i
    return r
def joint(u, v):
    d = {}; return tuple(tuple('k' if x == 'k' else d.setdefault(x, len(d)) for x in w) for w in (u, v))
def load(path):
    C = json.load(open(path)); KK = {}
    for f, L in C['kernels'].items():
        D = {}
        for u, v, x in L:
            for a, b in ((u, v), (v, u)):
                q = joint(a, b); assert D.setdefault(q, F(x)) == F(x)
        assert all(len(a) <= DEG[f] and len(b) <= DEG[f] for a, b in D); KK[f] = D
    assert set(KK) == set(DEG) and C['k'] == 2; return C['n'], F(C['c']), KK
def patterns(L, marked=False):
    def rec(w, k):
        if len(w) == L: yield tuple(w); return
        for x in list(range(k+1))+(['k'] if marked else []): yield from rec(w+[x], k+(x == k))
    return list(rec([], 0))
def coefficient(w, n, c, KK):
    """coefficient of the word w in the right-hand side: u* is the reversed word u"""
    L = len(w); s = F(0); g = lambda f, u, v: KK[f].get(joint(u, v), 0) if len(u) <= DEG[f] and len(v) <= DEG[f] else 0
    for i in range(L+1):
        u, v = w[:i][::-1], w[i:]; s += g('S0', u, v)+n*n*g('T', u, v)+c*n*g('P', u, v)
        if i+1 <= L: k = w[i]; m = lambda z: tuple('k' if x == k else x for x in z); s += g('Ak', m(u), m(w[i+1:]))
        if i+2 <= L and w[i] == w[i+1]: s -= g('P', u, w[i+2:])
        if i+4 <= L and w[i] == w[i+3] and w[i+1] == w[i+2]: s -= g('T', u, w[i+4:])
    return s
def identity(path, L, n_override=None):
    n, c, KK = load(path); n = n_override or n; bad = 0; P = patterns(L)
    for w in P: bad += coefficient(w, n, c, KK) != (n*(n-1) if L == 0 else -1 if w == (0, 1, 1, 0) else 0)
    return ('identity length %d' % L, len(P), bad == 0)
def features(D, marked, r):
    out = []
    for L in range(D+1):
        for w in patterns(L, marked):
            j = len(set(w)-{'k'}); out += [(w, j, i) for i in permutations(range(j), r)]
    return out
def fill(w, j, fixed, pool, N, taken):
    """all ways to give the free slots distinct letters: letters of `pool` (specific) or new interchangeable ones; yields (word, new letters used, multiplicity)"""
    free = [s for s in range(j) if s not in fixed]
    def rec(t, m, new, mult):
        if t == len(free): yield tuple('k' if x == 'k' else m[x] for x in w), new, mult; return
        used = set(m.values())
        for x in pool:
            if x not in used: yield from rec(t+1, {**m, free[t]: x}, new, mult)
        avail = N-len(pool)-len(new)
        if avail > 0: z = (taken, len(new)); yield from rec(t+1, {**m, free[t]: z}, new+[z], mult*avail)
    yield from rec(0, dict(fixed), [], 1)
def gram(K, B, r, N, rows):
    """rows of <F_b f, K F_b' f>/2^r (signs of the first argument fixed to +, by the symmetry swapping 2t-1 and 2t)"""
    base = [(t, s) for t in range(r) for s in (0, 1)]; right = {}; out = {}
    for a in rows:
        w, j, i = B[a]; R = [F(0)]*len(B)
        for x, new, mult in fill(w, j, {i[t]: (t, 0) for t in range(r)}, base, N, 'x'):
            for b in range(a, len(B)):
                w2, j2, i2 = B[b]; key = (b, len(new))
                if key not in right:                                                  # fillings of the second word depend only on the number of new letters
                    P = base+[('x', q) for q in range(len(new))]; right[key] = [(y, (-1)**sum(sg)*m2) for sg in product((0, 1), repeat=r) for y, _, m2 in fill(w2, j2, {i2[t]: (t, sg[t]) for t in range(r)}, P, N, 'y')]
                acc = {}
                for y, m2 in right[key]: q = joint(x, y); acc[q] = acc.get(q, 0)+m2
                R[b] += mult*sum(m2*K.get(q, 0) for q, m2 in acc.items() if m2)
        out[a] = R
    return out
def level(path, fam, r, part=0, parts=1):
    n, c, KK = load(path); N = n-(fam == 'Ak'); B = features(DEG[fam], fam == 'Ak', r); return fam, r, len(B), gram(KK[fam], B, r, N, range(part, len(B), parts))
def positive(args):
    fam, r, M = args; k = len(M); null = ''
    if r == 0 and fam != 'T':                                                          # the all-ones vector (scalar point A = 1) is an exact null vector; index 0 is the empty word
        if any(sum(R) != 0 for R in M): return 'PSD %s level %d' % (fam, r), k, False
        M = [R[1:] for R in M[1:]]; null = ' (null vector removed)'
    M = [R[:] for R in M]; mn = None
    for i in range(len(M)):
        d = M[i][i]
        if d <= 0: return 'PSD %s level %d' % (fam, r), k, False
        for j in range(i+1, len(M)):
            if M[i][j]:
                q = M[i][j]/d; Mj = M[j]; Mi = M[i]
                for l in range(j, len(M)): Mj[l] -= q*Mi[l]
    return 'PSD %s level %d%s' % (fam, r, null), k, True
def dims(n):
    ok = True
    for fam, D in DEG.items():
        N = n-(fam == 'Ak'); h = []
        for r in range(D+1): h.append(ff(N, r)-sum(comb(r, q)*h[q] for q in range(r)))                              # dim H_r: functions on injective r-tuples = one copy of H_q per q-subset of slots
        cnt = [len(features(D, fam == 'Ak', r))//factorial(r) for r in range(D+1)]; ok &= sum(a*b for a, b in zip(cnt, h)) == sum(n**L for L in range(D+1)) and N >= 2*D
    return ok
def main(path):
    t0 = time.time(); n, c, KK = load(path); res = [('Lemma K constant', 1, 2*c*c >= 1 and (2*c*c-1)**2 >= n), ('dimension count', 1, dims(n))]
    with ProcessPoolExecutor(max_workers=min(10, os.cpu_count() or 1)) as ex:
        ids = [ex.submit(identity, path, L) for L in range(9)]+[ex.submit(identity, path, 4, n+1)]; jobs = []
        for fam, D in DEG.items():
            for r in range(D+1): jobs += [ex.submit(level, path, fam, r, p, 6 if fam == 'S0' and r in (1, 2, 3) else 1) for p in range(6 if fam == 'S0' and r in (1, 2, 3) else 1)]
        G = {}
        for j in jobs: fam, r, k, rows = j.result(timeout=900); G.setdefault((fam, r), [None]*k); [G[fam, r].__setitem__(a, R) for a, R in rows.items()]
        for M in G.values():
            for a in range(len(M)):
                for b in range(a): M[a][b] = M[b][a]
        res += list(ex.map(positive, [(f, r, M) for (f, r), M in G.items()])); I = [x.result(timeout=900) for x in ids]; res += I[:-1]; res.append(('control: n+1 is rejected', 1, not I[-1][2]))
    q = next(p for p in KK['S0'] if len(p[0]) == 2 and len(p[1]) == 2); K2 = dict(KK, S0=dict(KK['S0'])); K2['S0'][q] += F(1, 2**100); w = q[0][::-1]+q[1]; res.append(('control: one entry changed by 2^-100 is rejected', 1, coefficient(w, n, c, K2) != coefficient(w, n, c, KK)))
    for name, k, ok in res: print('%-48s size/words %5d  %s' % (name, k, 'PASS' if ok else 'FAIL'))
    good = all(x[2] for x in res); print('n =', n, 'VERIFIED: k = 2 holds for this n and every d' if good else 'FAILED', '%.0fs' % (time.time()-t0)); return good
if __name__ == '__main__': sys.exit(0 if main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'workspace', 's24_k2_cert_n38.json')) else 1)
