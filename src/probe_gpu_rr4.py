"""GPU search. usage: probe_gpu_rr4.py JOB   (JOB in m5, n4, mid, big, seeds, loewner); each <=55s.
Parametrisation: A_i=C^{-1}L_iL_i^*C^{-*}, CC^*=sum L_iL_i^* (sum A_i=I, or <=I with slack L_0). Objective is
(S_m)_{11}: by unitary invariance its sup equals sup lambda_max. Final values re-evaluated by rr_lib.ratios."""
import sys,time,math,itertools,json
from rr_lib import *
dev='cuda:0' if torch.cuda.is_available() else 'cpu'; T0=time.time(); BUD=52
def build(L,slack):
    T=torch.einsum('...iar,...ibr->...ab',L,L.conj()); d=L.shape[-2]
    C=torch.linalg.cholesky(T+1e-12*torch.eye(d,dtype=L.dtype,device=L.device))
    V=torch.linalg.solve_triangular(C.unsqueeze(-3),L,upper=False); A=V@V.mH
    return A[...,1:,:,:] if slack else A
def run(m,n,d,r,cplx,sign,batch=96,steps=300,slack=False,init=None,lr=.05,tmax=6.):
    t0=time.time(); dt=torch.complex128 if cplx else torch.float64
    L=init.clone() if init is not None else torch.randn(batch,n+slack,d,r,dtype=dt,device=dev)
    L=L.requires_grad_(True); opt=torch.optim.Adam([L],lr=lr); best=(-9,None)
    for k in range(steps):
        if time.time()-t0>tmax: break
        for g in opt.param_groups: g['lr']=lr*(.02+.98*.5*(1+math.cos(math.pi*k/steps)))
        A=build(L,slack); S=(S4_fast(A) if m==4 and n>7 else S_dp(A,m,row=True))[...,0,0].real
        opt.zero_grad(); (-sign*S).sum().backward(); opt.step()
        with torch.no_grad(): L/=L.abs().amax((-1,-2,-3),keepdim=True).clamp_min(1e-9)
    with torch.no_grad():
        A=build(L,slack); R=ratios(A,m)[0 if sign>0 else 1]; R=torch.nan_to_num(R,nan=-9.); i=int(R.argmax())
    return float(R[i]),A[i].cpu()
def line(tag,**k):
    out=[]
    for sg in (1,-1):
        if time.time()-T0>BUD: return
        v,A=run(sign=sg,**k); out.append((v,A))
    A=out[0][1]; dev0=float((A-A.mean(0)).abs().max())
    print('%-6s n=%2d d=%d r=%d %s R+=%.9f (max|A_i-mean|=%.1e) R-=%.9f  [%.0fs]'%(tag,k['n'],k['d'],k['r'],'C' if k['cplx'] else 'R',out[0][0],dev0,out[1][0],time.time()-T0),flush=True)
    return out
job=sys.argv[1]; torch.manual_seed(1)
if job=='m5':
    top=(0,None)
    for d,r in ((2,1),(2,2),(3,1),(3,3),(4,1),(4,2),(5,1),(5,2),(6,1),(6,2),(6,3),(8,2),(8,3),(10,3)):
        for cp in (0,1):
            if time.time()-T0>BUD: break
            v,A=run(5,5,d,r,cp,-1,batch=128,steps=400,tmax=3.5)
            print('m=5 n=5 d=%d r=%d %s  R-=%.8f'%(d,r,'RC'[cp],v),flush=True)
            if v>top[0]: top=(v,A,(d,r,cp))
    v,_=run(5,5,3,3,1,1,batch=64,steps=300,tmax=3); print('m=5 R+ (d=3) %.8f'%v)
    print('best',top[0],top[2]); torch.save(top[1],'workspace/logs/m5_best.pt')
elif job=='n4':
    for d,r in ((2,1),(2,2),(3,1),(3,2),(3,3),(4,1),(4,2),(4,4),(5,2),(5,5),(6,2),(6,6)):
        for cp in (0,1): line('n4',m=4,n=4,d=d,r=r,cplx=cp,tmax=1.0,batch=64,steps=250)
elif job=='mid':
    for n in (5,6,7,8):
        for d,r in ((2,1),(3,1),(3,3),(4,2),(5,5)):
            for cp in (0,1): line('mid',m=4,n=n,d=d,r=r,cplx=cp,tmax=.6,batch=48,steps=200)
elif job=='big':
    for n in (10,12,16,24,40):
        for d,r in ((2,1),(3,3),(4,1),(5,2)):
            for cp in (0,1): line('big',m=4,n=n,d=d,r=r,cplx=cp,tmax=.6,batch=16,steps=120)
elif job=='seeds':
    c=lambda x:torch.as_tensor(x,dtype=torch.complex128)
    w=np=None; om=complex(math.cos(2*math.pi/3),math.sin(2*math.pi/3)); S=[]
    a5=c(torch.load('workspace/logs/m5_best.pt')) if os.path.exists('workspace/logs/m5_best.pt') else None
    def vecs(name,V): S.append((name,torch.stack([V[i][:,None] for i in range(len(V))])))
    s2=2**-.5
    vecs('zhao',c([[s2,0],[0,s2],[.5,-.5],[.5,.5]])); vecs('trine+axis',c([[1,0],[-.5,.866],[-.5,-.866],[0,.3]]))
    vecs('SIC2',c([[1,0],[3**-.5,(2/3)**.5],[3**-.5,(2/3)**.5*om],[3**-.5,(2/3)**.5*om**2]]))
    vecs('MUB2',c([[1,0],[0,1],[s2,s2],[s2,-s2],[s2,1j*s2],[s2,-1j*s2]]))
    vecs('ETF3x4',c([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])); vecs('ETF3x7',c([[complex(math.cos(2*math.pi*j*k/7),math.sin(2*math.pi*j*k/7)) for k in (1,2,4)] for j in range(7)]))
    vecs('roots5',c([[math.cos(math.pi*j/5),math.sin(math.pi*j/5)] for j in range(5)]))
    if a5 is not None:
        e,U=torch.linalg.eigh(a5); S.append(('m5best',U*e.clamp_min(0).sqrt()[...,None,:])); S.append(('m5drop1',(U*e.clamp_min(0).sqrt()[...,None,:])[:4]))
    for nm,L0 in S:
        n,d,r=L0.shape
        for eps in (.02,.3):
            L=L0.to(dev)+eps*L0.abs().max()*torch.randn(48,n,d,r,dtype=torch.complex128,device=dev)
            o=[run(4,n,d,r,1,sg,init=L,steps=250,tmax=1.3,lr=.02)[0] for sg in (1,-1)]
            r0=[float(x) for x in ratios(build(L0,False))]
            print('seed %-10s n=%d d=%d eps=%.2f start(R+,R-)=(%.4f,%.4f) -> R+=%.9f R-=%.9f'%(nm,n,d,eps,*r0,*o),flush=True)
elif job=='loewner':
    # sup over tuples of -lambda_min(c P^4 -+ S_4)/(c |P|^4), and Tr S_4/(c Tr P^4)
    def go(f,n,d,r,cp,t=2.):
        t0=time.time(); L=torch.randn(48,n,d,r,dtype=torch.complex128 if cp else torch.float64,device=dev,requires_grad=True); o=torch.optim.Adam([L],lr=.03)
        while time.time()-t0<t:
            v=f(L@L.mH); o.zero_grad(); (-v).sum().backward(); o.step()
        A=L@L.mH; v=f(A).detach(); i=int(v.argmax()); return float(v[i]),A[i].detach().cpu()
    def lo(sg):
        def f(A):
            A=A/torch.linalg.eigvalsh(A.sum(-3))[...,-1,None,None,None]; P=A.sum(-3); c=c_n(A.shape[-3]); S=S4_fast(A); S=(S+S.mH)/2
            return -torch.linalg.eigvalsh(P@P@P@P-sg*S/c)[...,0]
        return f
    def tr(sg):
        def f(A):
            P=A.sum(-3); P2=P@P; return sg*torch.einsum('...ii->...',S4_fast(A)).real/(c_n(A.shape[-3])*torch.einsum('...ij,...ji->...',P2,P2).real)
        return f
    for n,d,r in ((4,2,1),(4,3,3),(6,3,2),(8,2,2)):
        for nm,f in (('Loewner cP^4-S4 violation',lo(1)),('Loewner cP^4+S4 violation',lo(-1)),('Tr S4/(c Tr P^4)',tr(1)),('-Tr S4/(c Tr P^4)',tr(-1))):
            v,A=go(f,n,d,r,1); print('n=%d d=%d r=%d %-26s sup=%.6f'%(n,d,r,nm,v),flush=True)
print('done %.0fs'%(time.time()-T0))
