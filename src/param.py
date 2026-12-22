from orbit_sdp import *
import sympy as sp
n=sp.symbols('n',positive=True)
KEEP={'A0_triv': ['', 'ab'], 'A0_std': ['xy', 'yx'], 'A0_sym2': ['sym2'], 'A1_triv': ['', 'a', '1a', 'a1', 'ab'], 'A1_std': ['x', '1x', 'x1', 'xy', 'yx'], 'A1_sym2': ['sym2']}
def system(sign, keep=KEEP):
    B=build_blocks(n,'01',keep); g={}; eq={}
    for name,T,M in B:
        for i in range(len(T)):
            for j in range(i,len(T)):
                s=sp.Symbol('%s_%d%d'%(name.replace('_','').replace('triv','t').replace('std','s').replace('sym2','q'),i,j)); g[(name,i,j)]=s
                for (a,b) in {(i,j),(j,i)}:
                    for p,c in M[a][b].items():
                        eq[p]=eq.get(p,0)+s*c
    tgt={(): ff(n,4)/n**4, (0,1,2,3): -sign*ff(n,4)}
    E=[sp.expand(sp.cancel(eq.get(p,0)-tgt.get(p,0))) for p in set(eq)|set(tgt)]
    return B,g,dict(zip(list(set(eq)|set(tgt)),E))
if __name__=='__main__':
    B,g,E=system(1)
    v=list(g.values())
    print(len(v),'unknowns')
    for p in sorted(E,key=lambda p:(len(p),p)): print(p, sp.factor(E[p]) if p!=() else E[p])
    sol=sp.solve([e for e in E.values() if e!=0],v,dict=True)
    print('nsol',len(sol)); s=sol[0]; print('free',[x for x in v if x not in s])
    for k in v:
        if k in s: print(k,'=',sp.factor(s[k]))
