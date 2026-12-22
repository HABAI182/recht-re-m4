"""re-solve the linear system with A0-block entries as free parameters (no spurious n=4 poles)"""
from param import *
def reduced(sign, extra=lambda g:[] , keep=KEEP):
    B,g,E=system(sign,keep)
    v=list(g.values())
    pref=['A1t_44','A0t_11','A0s_00','A0s_01','A0s_11','A0q_00','A1s_03','A1t_04','A1t_11','A0t_01','A1t_03','A1s_00']
    order=[x for x in v if x.name not in pref]+[x for p in reversed(pref) for x in v if x.name==p]
    eqs=[e for e in E.values() if e!=0]+extra(g)
    sol=sp.solve(eqs,order,dict=True)
    assert len(sol)==1
    s=sol[0]; return B,g,s,[x for x in order if x not in s]
if __name__=='__main__':
    # kernel of A1_triv at the commuting point A_i=1/n
    kv=[1,(n-1)/n,(n-1)/n**2,(n-1)/n**2,(n-1)*(n-2)/n**2]
    ker=lambda g:[sum(g[('A1_triv',min(i,j),max(i,j))]*kv[j] for j in range(5)) for i in range(5)]
    for sign,ex in ((1,ker),(-1,lambda g:[])):
        B,g,s,free=reduced(sign,ex)
        print('SIGN',sign,'free',free)
        for k in g.values():
            if k in s: print(k,'=',sp.factor(s[k]))
