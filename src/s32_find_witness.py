"""Polish the hop chain at given k: bisection on n with L-BFGS, integer multiplicities, rational rounding, exact acceptance test. usage: k n_hi seconds"""
import os,sys,time,math,json; os.environ["HOP"]="h"
sys.path.insert(0,"src")
from s32_chain_opt import *
import s32_weakvar_k_verify as V
from fractions import Fraction as Q
from scipy.optimize import minimize
import numpy as np
k=int(sys.argv[1]); nhi=float(sys.argv[2]); TL=float(sys.argv[3]); K=k-1; T0=time.time(); H=K-1
def full(v):
    A=torch.zeros(1,H,K); O=torch.zeros(1,H,H); i=torch.arange(H); A[0,i,i]=v[:H]; O[0,i,i]=v[H:2*H]; return [A,O,v[2*H:3*H][None],v[3*H][None],v[3*H+1][None]]
def ev(v,n):
    t=torch.tensor(np.clip(v,-60,60),requires_grad=True); f,c=model(full(t),k,n,raw=True); J=[torch.autograd.grad(z,t,retain_graph=True)[0].numpy() for z in [f[0]]+[torch.log(c[0,i]) for i in range(K)]]
    return f.item(),np.log(c.detach().numpy()[0]),J[0],np.array(J[1:])
def sol(v,n):
    """maximise F subject to log(eigenvalues of X_k) <= 0"""
    C={}
    def e(u):
        key=u.tobytes()
        if key not in C: C.clear(); C[key]=ev(u,n)
        return C[key]
    best=(-1e9,v)
    for it in range(4):
        r=minimize(lambda u:-e(u)[0],best[1],jac=lambda u:-e(u)[2],constraints=[dict(type="ineq",fun=lambda u:-e(u)[1],jac=lambda u:-e(u)[3])],bounds=[(a-1.,a+1.) for a in best[1]],method="SLSQP",options=dict(maxiter=300,ftol=1e-13))
        f=model(full(torch.tensor(r.x)),k,n)[0].item() if np.isfinite(r.x).all() else -1e9
        if f>best[0]+1e-8: best=(f,r.x)
        else: break
    return best
a2=[.88,.95,1.45,2.6][:H]; b2=[.68,.9,1.43,2.6][:H]; p={3:[.39,.61],4:[.41,.05,.54],5:[.396,.07,.023,.51],6:[.39,.08,.025,.01,.495]}[k]; x2=[.0103,5.4e-4,2e-5,7e-7][k-3]; S=[824,2.2e5,1.08e8,8e10][k-3]
v=np.array([.5*math.log(z) for z in a2]+[.5*math.log(z) for z in b2]+[math.log(q/p[-1]) for q in p[:-1]]+[.5*math.log(x2),math.log(S)])
rng=np.random.default_rng(0); f,v=sol(v,nhi); print("start",nhi,f,flush=True)
while f<=0 and time.time()-T0<TL*.4:
    for _ in range(4):
        g,u=sol(v+.15*rng.standard_normal(len(v)),nhi)
        if g>f: f,v=g,u
    if f<=0: nhi*=2; f,v=sol(v,nhi); print("raise",nhi,f,flush=True)
hi,lo=nhi,None; vb=v
while time.time()-T0<TL*.75 and (lo is None or hi/lo>1+3e-5):
    n=hi/1.25 if lo is None else math.sqrt(hi*lo); g,u=sol(vb,n)
    if g<=0:
        for _ in range(3):
            g2,u2=sol(vb+.05*rng.standard_normal(len(v)),n)
            if g2>g: g,u=g2,u2
            if g>0: break
    if g>0: hi,vb=n,u
    else: lo=n
print("leading-order threshold",lo,hi,"F",sol(vb,hi)[0],flush=True)
def rat(x,rel): return Q(x).limit_denominator(max(10,int(1/(rel*min(x,1)))))
def attempt(n,rel=1e-10):
    f,u=sol(vb,n); 
    if f<=0: return None
    fr=model(full(torch.tensor(u)),k,n,True); B,p,x2,S=fr[1][0],fr[2][0],fr[3].item(),fr[4].item(); m=[max(1,round(p[t].item()*(n-2)/2)) for t in range(H)]; N=n-2-2*sum(m)
    for shrink in (1e-9,1e-8,1e-7,1e-6,1e-5):
        c=1-shrink; w=dict(k=k,m=m,N=N,z=0,a=[rat(math.sqrt(B[t,t,t].item()*c),rel) for t in range(H)],b=[rat(math.sqrt(B[t,t+1,t+1].item()*c),rel) for t in range(H)],x=rat(math.sqrt(x2),rel),g=rat(math.sqrt(S*n/N)*c,rel),eps=Q(1,10**(3+int(math.log10(n)))))
        r,t,cc=V.e_wr(w)
        if not V.v_below(w,r,t,cc): continue
        gap=V.e_wo_phi(w)-r
        if gap>0: return w,float(gap/w["eps"]**2)*n*(n-1)/2
        print('   rejected: exact F=%.5f leading F=%.5f shrink'%(float(gap/w['eps']**2)*n*(n-1)/2,f),shrink,flush=True); return None
    print('   X_k > 1',flush=True); return None
best=None; lo=int(lo or hi); n=int(hi*1.0005)+2; step=None
while time.time()-T0<TL*1.3:
    r=attempt(n)
    if r: best=(n,r); print("exact ok",n,"F=%.5f"%r[1],flush=True); hi_=n
    else: lo=max(lo,n) if best is None or n<best[0] else lo; print("fail",n,flush=True)
    if best is None: n=int(n*1.004)+1
    else:
        if best[0]-lo<=max(1,best[0]*2e-6): break
        n=(best[0]+lo)//2
if best:
    n,(w,F)=best; d=w["k"]+w["N"]; json.dump(dict(k=k,n=n,d=d,m=w["m"],N=w["N"],z=0,a=[str(q) for q in w["a"]],b=[str(q) for q in w["b"]],x=str(w["x"]),g=str(w["g"]),eps=str(w["eps"]),F_second_order=F),open(f"workspace/s32_witness_k{k}.json","w"),indent=1); print("saved",n,d,w["m"],w["N"],F)
