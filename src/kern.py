from param import KEEP
from orbit_sdp import *
import numpy as np
np.set_printoptions(precision=5,suppress=True,linewidth=160)
for sg in (1,-1):
  for n in (4,5,6,8,10):
    p,d,st,mom,G=solve(n,4,sg,blocks=build_blocks(n,'01',KEEP),tol=1e-9)
    for nm,T,g in G:
        if nm in('A1_triv','A1_std','A0_triv','A0_std'):
            w,V=np.linalg.eigh(g)
            for k in range(len(w)):
                if w[k]<1e-4*w[-1]:
                    v=V[:,k]; print(sg,n,nm,'ker',v/v[np.argmax(abs(v)>1e-3*abs(v).max())], w[k])
    if n in (5,10): 
        print({k:round(v*n**len(k),5) for k,v in mom.items() if len(k)<=4})
