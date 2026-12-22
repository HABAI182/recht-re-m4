"""Lean data for AutoMath/RechtRe5Upper from workspace/m5_n5_upper_cert.json (m = n = 5, upper side).

The certificate is averaged over S_5.  Its two invariant kernels K0(u,v), K1(u,v) (words of length <= 2, one marked letter for K1) are
expanded in the frame features of AutoMath.RechtReL7Core, restricted to words of length <= 2; the linear system for the 8 symmetric
matrices is solved exactly over Q.  All checks of the Lean side are repeated here with the Python copies in l7_gen_lean.py.
usage: m5_upper_gen_lean.py [--emit]"""
import itertools, json, os, sys
from fractions import Fraction as Fr
from math import gcd, lcm
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import l7_gen_lean as G7
from l7_gen_lean import code, canon_from, rgs_from, terms_z, star_check, coef_z, z_eqv, check_sdd, ker_check, fams_check, wrap, ints, nest, tree_lit
from m7_referee_r2_verify import dyadic_T
ROOT = r'D:\AutoMath\recht_re4'
G7.L = 2                                                             # word length in coef_z
J = json.load(open(ROOT + r'\workspace\m5_n5_upper_cert.json'))

# ---------------------------------------------------------------- kernels of the averaged certificate, as in the verifier of step 16
def vec(w, rows, mark):
    lab = [i for i in range(1, 6) if i != mark]; sh = [len(r) for r in rows]; w1 = sh[0] if sh else 0; cur = lab[w1:]; T = []
    for s in sh: T.append(cur[:s]); cur = cur[s:]
    cols = [[lab[c]] + [r[c] for r in T if len(r) > c] for c in range(w1)]; out = {}
    for ps in itertools.product(*[list(itertools.permutations(c)) for c in cols]):
        g = {}; sg = 1
        for c, p in zip(cols, ps):
            g.update(zip(c, p)); q = [c.index(x) for x in p]; sg *= (-1) ** sum(q[a] > q[b] for a in range(len(q)) for b in range(a + 1, len(q)))
        for pl in itertools.product(*[list(itertools.permutations(r)) for r in T]):
            m = {s: g[x] for Sr, r in zip(rows, pl) for s, x in zip(Sr, r)}; fr = [x for x in dict.fromkeys(w) if x != 'k' and x not in m]; av = [x for x in lab if x not in m.values()]
            for t in itertools.permutations(av, len(fr)):
                mm = dict(m); mm.update(zip(fr, t)); mm['k'] = mark; z = tuple(mm[x] for x in w); out[z] = out.get(z, 0) + sg
    nc = 1
    for c in cols: nc *= len(list(itertools.permutations(c)))
    return out, nc
def kernels():
    tot = [{}, {}]
    for B in J['blocks']:
        h = int(B['X'] == 'Ak'); mark = 1 if h else None
        V = [vec(tuple(w), [tuple(r) for r in S], mark) for w, S in B['basis']]
        for i, r in enumerate(B['gram']):
            for j, g in enumerate(r):
                g = Fr(g)
                if g:
                    for u, a in V[i][0].items():
                        for v, c in V[j][0].items():
                            b = [mark] if h else []; z = canon_from(b, u + v); key = (tuple(z[:len(u)]), tuple(z[len(u):]))
                            tot[h][key] = tot[h].get(key, 0) + g * a * c / V[i][1]
    for h in (0, 1):                                                 # orbit sums -> values; the marked letter runs over 5 letters
        for u, v in tot[h]:
            k, cnt = len(set(u + v) | set(range(h))), 1
            for j in range(h, k): cnt *= 5 - j
            tot[h][u, v] = tot[h][u, v] / cnt / (5 if h else 1)
    return tot

# ---------------------------------------------------------------- frame features on words of length <= 2
def feats(h):
    pats = [w for l in range(3) for w in rgs_from(l, h)]
    new = lambda p: [i for i, x in enumerate(p) if x >= h and x not in p[:i]]
    return {'0': (0, [(p, [(1, [])]) for p in pats]), '1': (1, [(p, [(1, [i])]) for p in pats for i in new(p)]),
            '2': (2, [(p, [(1, [0, 1]), (1, [1, 0])]) for p in pats if len(new(p)) == 2]), '11': (2, [(p, [(1, [0, 1]), (-1, [1, 0])]) for p in pats if len(new(p)) == 2])}
def solve(A, b):
    m, k = len(A), len(A[0]); M = [r[:] + [x] for r, x in zip(A, b)]; piv = []; r = 0
    for c in range(k):
        p = next((i for i in range(r, m) if M[i][c]), None)
        assert p is not None, 'singular'
        M[r], M[p] = M[p], M[r]; d = M[r][c]; M[r] = [x / d for x in M[r]]
        for i in range(m):
            if i != r and M[i][c]: f = M[i][c]; M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    assert all(not M[i][k] for i in range(r, m)), 'inconsistent'
    return [M[i][k] for i in range(k)]
def frame(K, h):
    F, a, b = feats(h), 5 - h, list(range(h)); var = [(s, i, j) for s, (c, fs) in F.items() for i in range(len(fs)) for j in range(i, len(fs))]; A, rhs = [], []
    for i in range(3):
        for j in range(3):
            for w in rgs_from(i + j, h):
                u, v = w[:i], w[i:]; pu, pv = canon_from(b, u), canon_from(b, v); row = []
                if len(set(w) | set(b)) > 5: continue
                e = lambda f, g: Fr((terms_z(a, u, v, g[1], f[1]) or [0])[0]) if f[0] == pu and g[0] == pv else Fr(0)
                for s, p, q in var: f, g = F[s][1][p], F[s][1][q]; row.append(e(f, g) + (e(g, f) if p != q else 0))
                A.append(row); rhs.append(Fr(K.get((tuple(u), tuple(v)), 0)))
    x = dict(zip(var, solve(A, rhs)))
    return {s: [[x[s, min(i, j), max(i, j)] for j in range(len(fs))] for i in range(len(fs))] for s, (c, fs) in F.items()}, F
def null(M):
    k = len(M); y = solve([r[1:] for r in M], [-r[0] for r in M]); return [Fr(1)] + y

def main():
    K = kernels(); out = []; ok = True
    for h in (0, 1): out.append(frame(K[h], h))
    den = lcm(*[x.denominator for Ms, _ in out for M in Ms.values() for r in M for x in r], 24)
    Q, R = den, -den * 625 // 24
    data, trees = [], []
    for h, (Ms, F) in enumerate(out):
        fams = []
        for s in F:
            M = [[int(x * den) for x in r] for r in Ms[s]]; g = 0
            for r in M:
                for x in r: g = gcd(g, x)
            M = [[x // g for x in r] for r in M]; y = None; C = M
            if h == 1 and s == '0':
                y = null([[Fr(x) for x in r] for r in M]); l = lcm(*[x.denominator for x in y]); y = [int(x * l) for x in y]; g2 = 0
                for x in y: g2 = gcd(g2, x)
                y = [x // g2 for x in y]; C = [r[1:] for r in M[1:]]; ok &= ker_check(len(M), [[[x] for x in r] for r in M], [[x] for x in y])
            T = dyadic_T(C); ok &= T is not None and check_sdd(len(C), C, T[0])
            fams.append(dict(s=s, c=F[s][0], feats=F[s][1], E=[g], M=[[[x] for x in r] for r in M], T=T[0], y=y))
            print(h, s, 'size', len(C), 'scale bits', g.bit_length(), 'entry bits', max(abs(x).bit_length() for r in M for x in r), 'T bits', max(abs(x).bit_length() for r in T[0] for x in r), 'y', y)
        ok &= fams_check(h, 5, fams); t = {}; cnt = 0
        for i in range(3):
            for j in range(3):
                for w in rgs_from(i + j, h):
                    cnt += 1; p = G7.star_rhs(5 - h, list(range(h)), w[:i], w[i:], fams)
                    while p and p[-1] == 0: p.pop()
                    if p: t[code(w[:i], w[i:])] = p
                    if len(set(w) | set(range(h))) <= 5: ok &= (p or [0])[0] == den * K[h].get((tuple(w[:i]), tuple(w[i:])), 0)
        ok &= all(star_check(t, [1], fams, 5, h, w[:i], w[i:]) for i in range(3) for j in range(3) for w in rgs_from(i + j, h))
        print('kernel', h, 'patterns', cnt, 'stored', len(t), 'ok', ok); data.append(fams); trees.append(t)
    t0 = [{k: [p[0]] for k, p in t.items()} for t in trees]; n = bad = 0
    for l in range(6):
        for w in rgs_from(l, 0): n += 1; bad += not z_eqv(coef_z(t0[0], t0[1], w), [Q] if not w else [R] if w == list(range(5)) else [])
    ok &= bad == 0; print('words', n, 'bad', bad, 'Q', Q, 'R', R, 'PASS' if ok else 'FAIL')
    if '--emit' in sys.argv and ok: emit(data, trees, Q, R)
    return ok

def emit(data, trees, Q, R):
    s = '''module

public import AutoMath.RechtReL7Core.Defs

/-!
# The certificate for five matrices: data and finite checks

The certificate writes `Q + R * S`, with `S` the sum of the products over distinct quintuples and
`R / Q = -625 / 24`, as an average of squares of words of length at most two around `1 - ∑ i, A i`
and around the `A k`. The two kernels of this average are given by frame features. Their values
are polynomials in `s = n - 5`; only the point `s = 0` is used, where `atZero` keeps the constant
coefficients. All checks are evaluated by the kernel.
-/

@[expose] public section

namespace AutoMath.RechtRe5Upper

open AutoMath.RechtReL7Core

/-- The kernel with every polynomial cut to its constant coefficient. -/
def atZero : IntTree → IntTree
  | .leaf => .leaf
  | .node k p l r => .node k [p.getD 0 0] (atZero l) (atZero r)

/-! ### The families -/
'''
    ff = lambda x: '⟨%s, %s⟩' % (ints(x[0]), nest(x[1], lambda t: '(%d, %s)' % (t[0], ints(t[1]))))
    for h, fams in enumerate(data):
        for F in fams:
            tag = '%d_%s' % (h, F['s'])
            s += '\n/-- The matrix of the family `%s`. -/\n' % tag + wrap('def M%s : PMat := %s' % (tag, nest(F['M'], lambda r: nest(r, ints)))) + '\n'
            s += '\n/-- The family `%s`. -/\n' % tag + wrap('def F%s : Fam := ⟨%d, %s, %s, M%s⟩' % (tag, F['c'], nest(F['feats'], ff), ints(F['E']), tag)) + '\n'
        s += '\n/-- The families with %s marked letter. -/\n' % ('one' if h else 'no') + wrap('def fams%d : List Fam := [%s]' % (h, ', '.join('F%d_%s' % (h, F['s']) for F in fams))) + '\n'
    s += '\n/-! ### The kernels -/\n'
    for h, t in enumerate(trees):
        s += '\n/-- The kernel with %s marked letter. -/\n' % ('one' if h else 'no') + wrap('def t%d : IntTree := %s' % (h, tree_lit(sorted(t.items()))[1:-1])) + '\n'
    s += '\n/-! ### The checks -/\n'
    for h, fams in enumerate(data):
        for F in fams:
            tag, k = '%d_%s' % (h, F['s']), len(F['M'])
            if F['y']:
                s += '\n/-- A vector in the kernel of the matrix. It belongs to the point `A i = 1 / 5`. -/\n' + wrap('def y%s : List ZPoly := %s' % (tag, nest([[x] for x in F['y']], ints))) + '\n'
                s += '\ntheorem ker%s : kerCheck %d M%s y%s = true := by decide +kernel\n' % (tag, k, tag, tag)
            sub, kk = ('(minorMat M%s)' % tag, k - 1) if F['y'] else ('M' + tag, k)
            s += '\n' + wrap('theorem sdd%s : ∃ T, checkSDD %d (coefMat 0 %s) T = true := ⟨%s, by decide +kernel⟩' % (tag, kk, sub, nest(F['T'], ints))) + '\n'
        s += '\ntheorem famsCheck%d : famsCheck %d 5 fams%d = true := by decide +kernel\n' % (h, h, h)
        s += '\ntheorem star%d : StarOk t%d [1] fams%d 5 %d 2 := by\n  unfold StarOk\n  decide +kernel\n' % (h, h, h, h)
    s += '\ntheorem words : WordsOk (atZero t0) (atZero t1) 2 5 [%d] [%d] := by\n  unfold WordsOk\n  decide +kernel\n' % (Q, R)
    open(ROOT + r'\AutoMath\RechtRe5Upper\Certificate.lean', 'w', encoding='utf-8', newline='\n').write(s + '\nend AutoMath.RechtRe5Upper\n')
if __name__ == '__main__': sys.exit(0 if main() else 1)
