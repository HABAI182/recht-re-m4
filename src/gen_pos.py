"""Emit the entrywise factorizations G_ij = sum_r w_r N_ri N_rj and pivot signs as Lean theorems."""
import re, sys, textwrap
from gen_ldl import data
def L(e): return re.sub(r'\s+', ' ', str(e).replace('**', ' ^ ').replace('*', ' * ').replace('/', ' / '))
def fill(s, ind='    ', w=94): return '\n'.join(textwrap.wrap(s, w, initial_indent=ind, subsequent_indent=ind + '  ', break_long_words=False, break_on_hyphens=False))
def neat(s): return s
def block(sg, key, f, m0):
    m, W, N = data(f'{sg}:{key}'); nm = f'{f}{sg}'; out = []
    c = f'(cert{sg} (s + 4))'
    out.append(f'/-- The weights of the factorization of the block `{f}` of `cert{sg}`. -/\nnoncomputable def w{nm} (s : ℝ) : Fin {len(W)} → ℝ :=\n' + fill('![' + ', '.join(L(w) for w in W) + ']'))
    out.append(f'/-- The factors of the block `{f}` of `cert{sg}`. -/\ndef N{nm} (s : ℝ) : Fin {len(W)} → Fin {m} → ℝ :=\n' + fill('![' + ', '.join('![' + ', '.join(L(x) for x in v) + ']' for v in N) + ']'))
    out.append(f'theorem w{nm}_nonneg {{s : ℝ}} (hs : 0 ≤ s) (r : Fin {len(W)}) : 0 ≤ w{nm} s r := by\n' +
      (f'  have h : 0 ≤ 400 * s ^ 2 - 1534 * s + 2288 := by nlinarith [sq_nonneg (800 * s - 1534)]\n'
       f'  have h\' : 0 ≤ 175 * s ^ 4 + 400 * s ^ 3 - 1534 * s ^ 2 + 2288 * s + 911 := by\n'
       f'    have : 0 ≤ 175 * s ^ 4 + s * (400 * s ^ 2 - 1534 * s + 2288) + 911 := by positivity\n    linarith\n' if nm == 'gL' else '') +
      f'  fin_cases r <;>\n    simp only [w{nm}, ' + ('Fin.reduceFinMk, ' if len(W) > 2 else '') + 'Matrix.cons_val, Fin.zero_eta, Fin.mk_one] <;>\n    positivity')
    for i in range(m):
        for j in range(i, m):
            terms = [f'w{nm} s {r} * N{nm} s {r} {i} * N{nm} s {r} {j}' for r in range(len(W))]
            out.append(f'theorem {nm}_{i}{j} {{s : ℝ}} (hs : 0 ≤ s) :\n    {c}.{f}{i}{j} =\n' + fill(' + '.join(terms), '      ') + ' := by\n'
              f'  have h1 : s + 4 - 1 = s + 3 := by ring\n  have h2 : s + 4 - 2 = s + 2 := by ring\n  have h3 : s + 4 - 3 = s + 1 := by ring\n'
              f'  simp only [cert{sg}, w{nm}, N{nm}, Matrix.cons_val, h1, h2, h3]\n  field_simp\n  ring')
    return '\n\n'.join(out)
B = [('A0_triv','g',2),('A0_std','h',2),('A1_triv','t',5),('A1_std','s',5)]
if __name__ == '__main__':
    for i in map(int, sys.argv[2]): print(block(sys.argv[1], *B[i]) + '\n')
