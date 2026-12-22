"""Emit AutoMath/RechtRe5/Certificate.lean from m5_certificate_exact.json."""
import json, re, textwrap, sympy as sp
C = json.load(open('workspace/m5_certificate_exact.json'))['gram']; n = sp.symbols('n')
def lean(e): return re.sub(r'\s+', ' ', e.replace('**', ' ^ ').replace('*', ' * ').replace('/', ' / '))
def wrap(name, e):
    s = f'  {name} := {lean(e)}'
    if len(s) > 98:
        i = s.rfind(' / (', 0, 99)
        if i > 0: s = s[:i] + ' /\n     ' + s[i+2:]
        else: s = s.replace(' := ', ' :=\n      ').replace(') / (', ') /\n        (')
    if any(len(l) > 100 for l in s.split('\n')):
        s = '\n'.join(textwrap.wrap(f'{name} := {lean(e)}', 96, initial_indent='  ', subsequent_indent='      ', break_long_words=False, break_on_hyphens=False))
    assert all(len(l) <= 100 for l in s.split('\n')), s
    return s
def weight(sg, blk, N):   # r = 4 q / (N (N - 3)), the weight of the ordered-pair form
    q = sp.sympify(C[sg][blk]['gram'][0][0]); return str(sp.factor(sp.cancel(4 * q / (N * (N - 3)))))
def cert(sg):
    out = []
    for block, f, m in (('A0_triv', 'g', 2), ('A0_std', 'h', 2), ('A1_triv', 't', 5), ('A1_std', 's', 5)):
        G = C[sg][block]['gram']
        for i in range(m):
            for j in range(i, m): out.append(wrap(f'{f}{i}{j}', G[i][j]))
    out += [wrap('r0', weight(sg, 'A0_sym2', n)), wrap('r1', weight(sg, 'A1_sym2', n - 1))]
    return '\n'.join(out)
HEAD = '''module

public import AutoMath.RechtRe4.Certificate

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# The certificate for products of length five

Exact Gram matrix entries, as rational functions of `n`, for the upper bound (`certU5`) and the
lower bound (`certL5`) of the fifth-order Recht–Ré inequality. The shape of the certificate is the
one used for products of length four.
-/

@[expose] public section

namespace AutoMath.RechtRe5

open RechtRe4 (Cert)

'''
if __name__ == '__main__':
    open('AutoMath/RechtRe5/Certificate.lean', 'w', encoding='utf-8', newline='\n').write(HEAD +
      '/-- The certificate for the upper bound. -/\nnoncomputable def certU5 (n : ℝ) : Cert where\n' + cert('U') +
      '\n\n/-- The certificate for the lower bound. -/\nnoncomputable def certL5 (n : ℝ) : Cert where\n' + cert('L') +
      '\n\nend AutoMath.RechtRe5\n')
