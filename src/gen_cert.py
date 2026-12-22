"""Emit the Lean definition of the exact certificate (both signs) from certificate_exact.json."""
import json, re
C = json.load(open('workspace/certificate_exact.json'))
def lean(e): return e.replace('**', ' ^ ').replace('*', ' * ').replace('/', ' / ')
def wrap(name, e):
    s = f'  {name} := {lean(e)}'
    if len(s) > 98:
        i = s.rfind(' / (', 0, 99)
        if i > 0: s = s[:i] + ' /\n     ' + s[i+2:]
        else: s = s.replace(' := ', ' :=\n      ').replace(') / (', ') /\n        (')
    assert all(len(l) <= 100 for l in s.split('\n')), s
    return s
RHO = {'U': ('2 * (n - 3) / n', '2 * (n - 3)'),
       'L': ('2 * (2 * n ^ 2 - 14 * n + 25) / (n * (n - 3))', '2 * (2 * n ^ 2 - 14 * n + 25) / (n - 3)')}
def cert(sg):
    out = []
    for block, f, m in (('A0_triv', 'g', 2), ('A0_std', 'h', 2), ('A1_triv', 't', 5), ('A1_std', 's', 5)):
        G = C[f'{sg}:{block}']['gram']
        for i in range(m):
            for j in range(i, m): out.append(wrap(f'{f}{i}{j}', G[i][j]))
    out += [f'  r0 := {RHO[sg][0]}', f'  r1 := {RHO[sg][1]}']
    return '\n'.join(out)
if __name__ == '__main__':
    print('/-- The certificate for the upper bound. -/\nnoncomputable def certU (n : ℝ) : Cert where\n' + cert('U'))
    print('\n/-- The certificate for the lower bound. -/\nnoncomputable def certL (n : ℝ) : Cert where\n' + cert('L'))
