"""GPU lower bounds on sup R_+- for m=5.  usage: m5_gpu_check.py n   (<=80s)"""
import sys,time,math,torch
from rr_lib import *
dev='cuda:0'; T0=time.time(); BUD=78; n=int(sys.argv[1]); torch.manual_seed(5+n)
def build(L):
    T=torch.einsum('...iar,...ibr->...ab',L,L.conj()); d=L.shape[-2]
    C=torch.linalg.cholesky(T+1e-13*torch.eye(d,dtype=L.dtype,device=L.device))
    V=torch.linalg.solve_triangular(C.unsqueeze(-3),L,upper=False); return V@V.mH
def run(d,r,cp,sign,batch,tmax,steps=100000,lr=.05):
    dt=torch.complex128 if cp else torch.float64; t0=time.time()
    L=torch.randn(batch,n,d,r,dtype=dt,device=dev).requires_grad_(True); opt=torch.optim.Adam([L],lr=lr)
    while (el:=time.time()-t0)<tmax:
        for g in opt.param_groups: g['lr']=lr*(.005+.995*.5*(1+math.cos(math.pi*el/tmax)))
        S=S_dp(build(L),5,row=True)[...,0,0].real
        opt.zero_grad(); (-sign*S).sum().backward(); opt.step()
        with torch.no_grad(): L/=L.abs().amax((-1,-2,-3),keepdim=True).clamp_min(1e-9)
    with torch.no_grad():
        A=build(L); R=torch.nan_to_num(ratios(A,5)[0 if sign>0 else 1],nan=-9.); i=int(R.argmax())
    return float(R[i]),A[i].cpu()
best={1:0,-1:0}
for sign,d,r,cp,t in ((-1,2,1,1,5),(-1,3,1,1,5),(-1,3,2,1,8),(-1,4,2,1,12),(-1,4,2,0,8),(-1,5,2,1,10),(-1,6,3,1,10),(1,3,2,1,6),(1,4,2,1,6)):
    if time.time()-T0+t>BUD: break
    v,A=run(d,r,cp,sign,64,t)
    if v>best[sign]: best[sign]=v; torch.save(A,'workspace/logs/m5_gpu_best_n%d_%s.pt'%(n,'U' if sign>0 else 'L'))
    print('n=%d %s d=%d r=%d %s best=%.8f [%.0fs]'%(n,'R+' if sign>0 else 'R-',d,r,'RC'[cp],v,time.time()-T0),flush=True)
print('BEST n=%d R+=%.8f R-=%.8f'%(n,best[1],best[-1]))
