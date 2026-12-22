import sys
from m5_param import *
import numpy as np
np.set_printoptions(precision=5,suppress=True,linewidth=170)
sg=1 if sys.argv[1]=='U' else -1
for nv in (6,7,8,12,40):
    p,d,st,mom,G=solve(nv,5,sg,blocks=build_blocks(nv,'01',KEEP),tol=1e-10)
    print('==',sys.argv[1],nv,'ratio on 16 words %.7f'%(p*nv**5/ff(nv,5)),st)
    for nm,T,g in G:
        w,V=np.linalg.eigh(g); print(nm,'eig/max',w/w[-1])
        for k in range(len(w)):
            if w[k]<1e-5*w[-1]: v=V[:,k]; print('    ker',v/v[np.argmax(abs(v)>1e-3)])
B,g,s,free=reduced5(sg)
print('free',free)
for k in g.values():
    if k in s: print(k,'=',sp.factor(s[k]))
