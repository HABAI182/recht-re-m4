"""m=5: affine-in-parameters blocks after removing forced kernels; analytic centres per n. usage: m5_center.py U|L"""
import sys,pickle
from m5_param import *
import numpy as np
from center import center
KV=[1,(n-1)/n,(n-1)/n**2,(n-1)/n**2,(n-1)*(n-2)/n**2]; CV=[0,1,-1,1,-1]
def rows(g,nm,v): return [sum(g[(nm,min(i,j),max(i,j))]*v[j] for j in range(5)) for i in range(5)]
def setup5(sign):
    ex=lambda g: rows(g,'A1_std',CV)+(rows(g,'A1_triv',KV) if sign==1 else [])
    B,g,s,free=reduced5(sign,ex); blocks=[]
    for name,T,M in B:
        idx=list(range(len(T)))
        if name=='A1_std': idx=[0,1,2,3]
        if name=='A1_triv' and sign==1: idx=[1,2,3,4]
        q=lambda a,b:(lambda y:s.get(y,y))(g[(name,min(a,b),max(a,b))])
        E=sp.Matrix(len(idx),len(idx),lambda a,b:q(idx[a],idx[b])).applyfunc(sp.expand)
        blocks.append((name,E.subs({f:0 for f in free}).applyfunc(sp.factor),[E.applyfunc(lambda e:sp.factor(e.coeff(f))) for f in free]))
    return free,blocks,(B,g,s)
if __name__=='__main__':
    sg=sys.argv[1]; sign=1 if sg=='U' else -1
    free,blocks,ex=setup5(sign); pickle.dump((free,blocks,ex),open('workspace/m5_setup_%s.pkl'%sg,'wb'))
    print(sg,[f.name for f in free],flush=True)
    # was the std kernel forced? evaluate v^T G v on the un-kerneled solution
    B,g,s,fr=reduced5(sign); q=sum(CV[i]*CV[j]*s.get(g[('A1_std',min(i,j),max(i,j))],g[('A1_std',min(i,j),max(i,j))]) for i in range(5) for j in range(5))
    print('v^T A1_std v =',sp.factor(q))
    if sign==1:
        q=sum(KV[i]*KV[j]*s.get(g[('A1_triv',min(i,j),max(i,j))],g[('A1_triv',min(i,j),max(i,j))]) for i in range(5) for j in range(5)); print('k^T A1_triv k =',sp.factor(q))
    F=[(nm,sp.lambdify(n,C0.tolist(),'math'),[sp.lambdify(n,C.tolist(),'math') for C in Cs]) for nm,C0,Cs in blocks]
    for nv in (6,7,8,9,10,12,16,24,40,80,200,1000):
        num=[(nm,np.array(c(float(nv)),float),np.array([np.array(x(float(nv)),float) for x in cs])) for nm,c,cs in F]
        t,x=center(num,len(free)); print(nv,'t=%.3g'%t,None if x is None else np.array2string(x,precision=4,suppress_small=True,max_line_width=200),flush=True)
