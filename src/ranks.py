from param import KEEP
from orbit_sdp import *
import numpy as np
np.set_printoptions(precision=5,suppress=True,linewidth=160)
for sg in (1,-1):
  for m_n in (4,5,10,50):
    p,d,st,mom,G=solve(m_n,4,sg,blocks=build_blocks(m_n,'01',KEEP),tol=1e-9)
    print('sign',sg,'n',m_n,st)
    for nm,T,g in G: print(nm,T,'eig',np.linalg.eigvalsh(g)); 
    if m_n in(5,10): [print(nm,'\n',g) for nm,T,g in G]
