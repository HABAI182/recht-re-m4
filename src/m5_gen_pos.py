"""Emit PositivityUpper.lean / PositivityLower.lean: G_ij = sum_r w_r N_ri N_rj with w_r >= 0, n = s + 6, 0 <= s.
The factorization is LDL^T of the certificate, recomputed here with a short elimination order (m5_gen_perm.py)."""
import json, re, sys, textwrap, functools, sympy as sp
n, s = sp.symbols('n s'); C = json.load(open('workspace/m5_certificate_exact.json'))['gram']
PERM = {'Ut': (0, 2, 1, 3, 4), 'Us': (2, 3, 1, 4, 0), 'Lt': (0, 1, 2, 3, 4), 'Ls': (2, 3, 1, 4, 0)}
B = [('A0_triv', 'g', 2), ('A0_std', 'h', 2), ('A1_triv', 't', 5), ('A1_std', 's', 5)]
NUM = {2: 'two', 4: 'four', 5: 'five'}
def data(sg, key, f):
    F = sp.QQ.frac_field(s); G = [[F.from_sympy(sp.sympify(e).subs(n, s + 6)) for e in r] for r in C[sg][key]['gram']]
    m = len(G); M = [r[:] for r in G]; W = []; N = []
    for p in PERM.get(sg + f, range(m)):
        d = M[p][p]
        if d == 0: assert all(r[p] == 0 for r in M); continue
        col = [M[i][p] / d for i in range(m)]
        M = [[M[i][j] - d * col[i] * col[j] for j in range(m)] for i in range(m)]
        c = [sp.cancel(F.to_sympy(x)) for x in col]
        E = functools.reduce(sp.lcm, [sp.fraction(x)[1] for x in c]); v = [sp.cancel(x * E) for x in c]
        g = functools.reduce(sp.gcd, v); N.append([sp.expand(sp.cancel(x / g)) for x in v]); W.append(sp.factor(sp.cancel(F.to_sympy(d) * g**2 / E**2)))
    assert all(x == 0 for r in M for x in r)
    for i in range(m):
        for j in range(m): assert G[i][j] == sum((F.from_sympy(w * v[i] * v[j]) for w, v in zip(W, N)), F.zero)
    return m, W, N
def L(e): return re.sub(r'\s+', ' ', str(e).replace('**', ' ^ ').replace('*', ' * ').replace('/', ' / '))
def fill(x, ind='    ', w=96): return '\n'.join(textwrap.wrap(x, w, initial_indent=ind, subsequent_indent=ind + '  ', break_long_words=False, break_on_hyphens=False))
def signed(W):   # factors with a negative coefficient
    out = []
    for w in W:
        for q in sp.fraction(w):
            for f, _ in sp.factor_list(q)[1]:
                if min(sp.Poly(f, s).all_coeffs()) < 0 and f not in out: out.append(f)
    return out
def block(sg, key, f):
    m, W, N = data(sg, key, f); nm = f + sg; k = len(W); out = []; bad = signed(W)
    print(sg, key, 'rank', k, 'signed factors', bad, file=sys.stderr)
    out.append(f'/-- The weights of the factorization of the block `{f}` of `cert{sg}5`. -/\nnoncomputable def w{nm} (s : ℝ) : Fin {k} → ℝ :=\n' + fill('![' + ', '.join(L(w) for w in W) + ']'))
    out.append(f'/-- The factors of the block `{f}` of `cert{sg}5`. -/\ndef N{nm} ({'s' if any(x.free_symbols for v in N for x in v) else '_s'} : ℝ) : Fin {k} → Fin {m} → ℝ :=\n' + fill('![' + ', '.join('![' + ', '.join(L(x) for x in v) + ']' for v in N) + ']'))
    hb = ''.join(f'  have hb{i} : 0 < {L(q)} := by\n    nlinarith [sq_nonneg (s - 1), mul_nonneg hs (sq_nonneg (s - 1)), pow_nonneg hs 3]\n' for i, q in enumerate(bad))
    # a signed factor is replaced by a variable q before field_simp, which would otherwise renormalize it and miss hn
    hbn = hb + ''.join(f'  obtain ⟨q{i}, hq{i}⟩ : ∃ q, q = {L(q)} := ⟨_, rfl⟩\n  rw [← hq{i}] at hb{i}\n' for i, q in enumerate(bad))
    out.append(f'theorem w{nm}_nonneg {{s : ℝ}} (hs : 0 ≤ s) (r : Fin {k}) : 0 ≤ w{nm} s r := by\n{hb}  fin_cases r <;>\n    simp only [w{nm}, ' + ('Fin.reduceFinMk, ' if k > 2 else '') + 'Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>\n    positivity')
    for i in range(m):
        for j in range(i, m):
            terms = [f'w{nm} s {r} * N{nm} s {r} {i} * N{nm} s {r} {j}' for r in range(k)]
            out.append(f'theorem {nm}_{i}{j} {{s : ℝ}} (hs : 0 ≤ s) :\n    (cert{sg}5 (s + 6)).{f}{i}{j} =\n' + fill(' + '.join(terms), '      ') + ' := by\n' + (hbn if min(i, j) >= 2 else '') +
              '  have h1 : s + 6 - 1 = s + 5 := by ring\n  have h2 : s + 6 - 2 = s + 4 := by ring\n  have h3 : s + 6 - 3 = s + 3 := by ring\n  have h4 : s + 6 - 4 = s + 2 := by ring\n'
              f'  simp only [cert{sg}5, w{nm}, N{nm}, Matrix.cons_val, h1, h2, h3, h4' + (''.join(f', ← hq{i}' for i in range(len(bad))) if min(i, j) >= 2 else '') + ']\n  field_simp\n' + (''.join(f'  subst hq{i}\n' for i in range(len(bad))) if min(i, j) >= 2 else '') + '  ring')
    gram = [f'theorem {nm}_isGram {{s : ℝ}} (hs : 0 ≤ s) : IsGram (cert{sg}5 (s + 6)).{f.upper()} := by', f'  refine ⟨{k}, w{nm} s, N{nm} s, w{nm}_nonneg hs, fun i j => ?_⟩', f'  rw [Fin.sum_univ_{NUM[k]}]',
      '  fin_cases i <;> fin_cases j <;> simp only [' + ('Fin.reduceFinMk, ' if m > 2 else '') + 'Fin.zero_eta, Fin.mk_one]']
    gram += [f'  · exact {nm}_{i}{j} hs' if i <= j else f'  · exact ({nm}_{j}{i} hs).trans (by ring)' for i in range(m) for j in range(m)]
    return '\n\n'.join(out + ['\n'.join(gram)])
HEAD = '''module

public import AutoMath.RechtRe4.Positivity
public import AutoMath.RechtRe5.Certificate

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Positivity of the Gram matrices: %s

With `n = s + 6`, each Gram matrix is an explicit sum of rank-one matrices whose weights are
rational functions of `s` that are nonnegative for `0 ≤ s`.
-/

@[expose] public section

namespace AutoMath.RechtRe5

open RechtRe4 (IsGram)

'''
if __name__ == '__main__':
    for sg, name in (('U', 'Upper'), ('L', 'Lower')):
        for idx, part, what in (((0, 1, 2), 'T', 'trivial blocks'), ((3,), 'S', 'standard block of the variables')):
            open(f'AutoMath/RechtRe5/Positivity{name}{part}.lean', 'w', encoding='utf-8', newline='\n').write(HEAD % f'{name.lower()} bound, {what}' + '\n\n'.join(block(sg, *B[i][:2]) for i in idx) + '\n\nend AutoMath.RechtRe5\n')
