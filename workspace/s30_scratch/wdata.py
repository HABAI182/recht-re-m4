"""write AutoMath/RechtRe8/WitnessData.lean from workspace/s28_m8_int_witnesses.json; every chain step is recomputed here"""
import json, sys
sys.path.insert(0,'src')
W=json.load(open('workspace/s28_m8_int_witnesses.json'))
name={8:'eight',9:'nine',10:'ten',11:'eleven',12:'twelve',13:'thirteen'}
def wrap(s,ind,width=98):
    out,line=[],''
    for tok in s.split(' '):
        if line and len(line)+1+len(tok)>width: out.append(line); line=ind+'  '+tok
        else: line=line+' '+tok if line else ind+tok
    return '\n'.join(out+[line])
vec=lambda v:'!['+', '.join(map(str,v))+']'
def M(w,j,a,b,k=('p','q','r','s')):
    p,q,r,s=(w[x] for x in k); return (p if a==j else q) if a==b else (r if j in(a,b) else s)
def wE(w,j,a,b,l):
    w0,w1,w2=w['w']; return 0 if l==j else w2 if j in(a,b) and l in(a,b) else w1 if j in(a,b) or l in(a,b) else w0
t='''module

public import Mathlib.Data.Fin.VecNotation

-- Only the check for a copyright header is disabled.
set_option linter.style.header false

/-!
# Integer data for the examples

The vectors obtained from the all-ones vector by applying the matrices with the indices
`7, 6, …, 0` one after the other, last vector first. For the upper bound a vector has the entries
`upV i a` at the coordinates and `upT i a b` at the pairs `a < b`; the entries for `a ≥ b` are zero.
-/

@[expose] public section

namespace AutoMath.RechtRe8
'''
for w in W:
    n=w['n']; nm=name[n]; c=w['c']
    if w['kind']=='lower':
        ch=w['chain']
        for i in range(8):
            assert [sum(M(w,i,a,b)*ch[i+1][b] for b in range(n)) for a in range(n)]==ch[i]
        t+=f'\n/-- The word applied step by step to the all-ones vector, for the lower bound with `n = {n}`. -/\ndef lowX_{nm} : Fin 9 → Fin {n} → ℤ :=\n  ![\n'+',\n'.join(wrap(vec(v),'    ') for v in ch)+']\n'
    else:
        V=[v for v,_ in w['chain']]; T=[[[T[a][b] if a<b else 0 for b in range(n)] for a in range(n)] for _,T in w['chain']]
        for i in range(8):
            j=i
            assert V[i]==[sum(M(w,j,a,b)*V[i+1][b] for b in range(n))+sum(wE(w,j,x,y,a)*T[i+1][x][y] for x in range(n) for y in range(x+1,n)) for a in range(n)]
            assert all(T[i][x][y]==sum(wE(w,j,x,y,b)*V[i+1][b] for b in range(n))+c*T[i+1][x][y] for x in range(n) for y in range(x+1,n))
        t+=f'\n/-- The coordinate part of the vectors for the upper bound with `n = {n}`. -/\ndef upV_{nm} : Fin 9 → Fin {n} → ℤ :=\n  ![\n'+',\n'.join(wrap(vec(v),'    ') for v in V)+']\n'
        t+=f'\n/-- The pair part of the vectors for the upper bound with `n = {n}`. -/\ndef upT_{nm} : Fin 9 → Fin {n} → Fin {n} → ℤ :=\n  ![\n'+',\n'.join('    ![\n'+',\n'.join(wrap(vec(r),'      ') for r in X)+']' for X in T)+']\n'
t+='\nend AutoMath.RechtRe8\n'
open('AutoMath/RechtRe8/WitnessData.lean','w',encoding='utf8',newline='\n').write(t)
print(len(t),'bytes; all chain steps agree')
