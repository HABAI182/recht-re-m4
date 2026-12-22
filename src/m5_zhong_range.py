"""where does Zhong's parity-quadrature positivity (eq. tar of arXiv:2610.04874, m=5, d=3) actually hold? float eigenvalues"""
import numpy as np
m,d=5,3; j=np.arange(m+1); t=np.cos(j*np.pi/m); e=np.where((j==0)|(j==m),1/(2*m),1/m); assert abs(e[1::2].sum()-.5)<1e-15
for n in range(6,25):
    lo=9
    for par in (0,1):
        for k in range(1,d+1):
            w=e*np.prod([(n/2*(1-t)-l)*(n/2*(1+t)-l)/(n*n/4) for l in range(k)],axis=0); V=np.vander(t,d-k+1); I=j%2==par
            lo=min(lo,np.linalg.eigvalsh((V[I].T*w[I])@V[I])[0])
    print(n,'min eig %.5f'%lo,'OK' if lo>-1e-12 else 'fails',flush=True)
