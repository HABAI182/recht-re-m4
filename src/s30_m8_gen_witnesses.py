"""Step 30: write AutoMath/RechtRe8/Witnesses.lean from workspace/s28_m8_int_witnesses.json. Run from the project root."""
import json
W=json.load(open('workspace/s28_m8_int_witnesses.json'))
name={8:'eight',9:'nine',10:'ten',11:'eleven',12:'twelve',13:'thirteen'}
def frac(w): 
    from fractions import Fraction as F
    return F(w['total'], w['bound'])
low=[w for w in W if w['kind']=='lower']; up=[w for w in W if w['kind']=='upper']
t='''module

public import AutoMath.RechtRe8.WitnessData
public import AutoMath.RechtRe8.WitnessFamily

-- Only the check for a copyright header is disabled.
set_option linter.style.header false
-- The checks run one after the other, which bounds the memory.
set_option Elab.async false

/-!
# The nine examples

Six examples for the lower bound, with `n = 8, 9, …, 13` matrices of size `n`, and three examples
for the upper bound, with `n = 8, 9, 10` matrices of size `n + n (n - 1) / 2`. All data are
integers. The average of the matrices is `1`. The value of the quadratic form of the average over
distinct octuples at the vector that is one on the first `n` coordinates and zero elsewhere, divided
by the square of the length of the vector, is approximately

'''
sg=lambda w: f"{float(frac(w)):.4f}"
t+="* "+", ".join(f"`{sg(w)}`" for w in low[:3])+",\n  "+", ".join(f"`{sg(w)}`" for w in low[3:])+" for the lower bound with `n = 8, 9, …, 13`;\n"
t+="* "+", ".join(f"`{sg(w)}`" for w in up)+" for the upper bound with `n = 8, 9, 10`.\n-/\n\n@[expose] public section\n\nnamespace AutoMath.RechtRe8\n\n/-! ### The lower bound -/\n"
for w in low:
    n=w['n'];nm=name[n]
    t+=f'''
/-- The lower bound fails for `n = {n}` in every dimension `d ≥ {n}`. -/
theorem not_lower_{nm} {{d : ℕ}} (hd : {n} ≤ d) : ¬ RechtRe8LowerHolds {n} d :=
  not_lower_of_chain (p := {w['p']}) (q := {w['q']}) (r := {w['r']}) (s := {w['s']}) (c := {w['c']})
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) lowX_{nm} ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) hd
'''
t+='\n/-! ### The upper bound -/\n'
for w in up:
    n=w['n'];nm=name[n];P,Q,R,S=w['schur'];w0,w1,w2=w['w']; a=f"(w₀ := {w0}) (w₁ := {w1}) (w₂ := {w2})"
    t+=f'''
/-- The upper bound fails for `n = {n}` in every dimension `d ≥ {w['d']}`. -/
theorem not_upper_{nm} {{d : ℕ}} (hd : {w['d']} ≤ d) : ¬ RechtRe8UpperHolds {n} d :=
  not_upper_of_chain (p := {w['p']}) (q := {w['q']}) (r := {w['r']}) (s := {w['s']}) (c := {w['c']})
    {a}
    (P := {P}) (Q := {Q}) (R := {R}) (S := {S})
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) upV_{nm} upT_{nm}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (le_of_eq_of_le (by decide +kernel) hd)
'''
t+='\nend AutoMath.RechtRe8\n'
print([l for l in t.split('\n') if len(l)>100])
open('AutoMath/RechtRe8/Witnesses.lean','w',encoding='utf8',newline='\n').write(t)
