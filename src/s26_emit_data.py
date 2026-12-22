"""Write AutoMath/WeakVarK2Sharp/Data.lean from workspace/s26_data.json (made by s26_gen_weakvar_sharp.py)."""
import json, os
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
rows = json.load(open(ROOT+'/workspace/s26_data.json'))
o = '''module

public import AutoMath.WeakVarK2Sharp.PairPoly

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Data of the model on ordered pairs for `n = 39, …, 51`

For each `n` the data consist of the eleven coefficients of the matrices, the bound `μ` and the
vector `(f; r, r, r)`. All inequalities are checked by evaluation over `ℤ`.
-/

@[expose] public section

namespace AutoMath.WeakVarK2Sharp

'''
for r in rows:
    n = r['par'][0]; toks = [str(x) for x in r['par']]; cur = '  ⟨'+toks[0]; L = []
    for t in toks[1:]:
        if len(cur)+len(t)+3 > 98: L.append(cur+','); cur = '    '+t
        else: cur += ', '+t
    L.append(cur+'⟩'); m, k = r['mu']; f, g = r['psi']
    o += '/-- The data for `n = %d`. -/\ndef par%d : Par ℤ :=\n%s\n\ntheorem good%d : Good par%d (%s * 10 ^ %d) %d %s := by\n  decide +kernel\n\n' % (n, n, '\n'.join(L), n, n, m, k, f, '(%d)' % g if g < 0 else g)
o += 'end AutoMath.WeakVarK2Sharp\n'
open(ROOT+'/AutoMath/WeakVarK2Sharp/Data.lean', 'w', encoding='utf8', newline='\n').write(o)
