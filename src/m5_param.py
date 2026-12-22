"""m=5: exact linear system (symbolic n) on the 16-word basis, and its reduction to free parameters."""
from orbit_sdp import *
import sympy as sp
n=sp.symbols('n',positive=True)
KEEP={'A0_triv':['','ab'],'A0_std':['xy','yx'],'A0_sym2':['sym2'],'A1_triv':['','a','1a','a1','ab'],'A1_std':['x','1x','x1','xy','yx'],'A1_sym2':['sym2']}
def system5(sign,keep=KEEP):
    B=build_blocks(n,'01',keep); g={}; eq={}
    for name,T,M in B:
        for i in range(len(T)):
            for j in range(i,len(T)):
                s=sp.Symbol('%s_%d%d'%(name.replace('_','').replace('triv','t').replace('std','s').replace('sym2','q'),i,j)); g[(name,i,j)]=s
                for (a,b) in {(i,j),(j,i)}:
                    for p,c in M[a][b].items(): eq[p]=eq.get(p,0)+s*c
    tgt={():ff(n,5)/n**5,(0,1,2,3,4):-sign*ff(n,5)}
    return B,g,{p:sp.expand(sp.cancel(eq.get(p,0)-tgt.get(p,0))) for p in set(eq)|set(tgt)}
def reduced5(sign,extra=lambda g:[],pref=None):
    B,g,E=system5(sign); v=list(g.values())
    pref=pref or ['A1t_44','A0t_11','A0s_00','A0s_01','A0s_11','A0q_00','A1s_03','A1t_04','A1t_11','A0t_01','A1t_03','A1s_00']
    order=[x for x in v if x.name not in pref]+[x for p in reversed(pref) for x in v if x.name==p]
    sol=sp.solve([e for e in E.values() if e!=0]+extra(g),order,dict=True); assert len(sol)==1,sol
    s=sol[0]; return B,g,s,[x for x in order if x not in s]
