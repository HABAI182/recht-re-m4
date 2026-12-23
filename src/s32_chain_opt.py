"""Signed-chain family. V = span(v_0..v_{K-1}) + R^N, K=k-1, y=v_0. Hop types t: D B_t D over all sign matrices D, B_t tridiagonal PSD, total fraction p_t;
jumps beta (x v_{K-1}+e_r)(..)^T, r=1..N, N = pJ n. With replacement everything is a scalar recursion with T_ij = sum_t p_t B_t[i,j]^2.
F to leading order in 1/n (exact values are computed later by s32_weakvar_k_verify.py). usage: k tau log10n0 dl seed IT"""
import os,sys,time,math
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ.setdefault(v,"2")
import torch
torch.set_default_dtype(torch.float64); torch.set_num_threads(2)
dg=lambda A:A.diagonal(dim1=-1,dim2=-2)
def model(P,k,n,out=False,raw=False):
    A,O,w,lx,lS=P; K=k-1; R,tau=A.shape[:2]
    L=torch.diag_embed(torch.exp(A))
    if K>1: L=L+torch.diag_embed(torch.exp(O),-1)
    if os.environ.get("HOP"):
        i=torch.arange(K-1); ww=torch.zeros(R,K-1,K); ww[:,i,i]=torch.exp(A[:,i,i]); ww[:,i,i+1]=torch.exp(O[:,i,i]); L=ww[...,None]
    B=L@L.mT; p=torch.softmax(torch.cat([w,torch.zeros(R,1)],1),1); pt,pJ=p[:,:-1],p[:,-1]; N=pJ*(n-2); x2=torch.exp(2*lx); S=torch.exp(lS)
    def rec(B,S):
        T=(pt[:,:,None,None]*B*B).sum(1); ap=lambda z:(T@z[:,:,None])[:,:,0]
        u=torch.zeros(R,K); u[:,-1]=1; ch=torch.ones(R,K); om=1+x2
        for j in range(k):
            wj=S*om; hop=ap(ch); ch=hop+wj[:,None]*x2[:,None]*u; om=x2*hop[:,-1]+wj*(x2*x2+(2*x2+1)/N)
        X=torch.zeros(R,K+1,K+1); X[:,range(K),range(K)]=hop; g=torch.cat([torch.zeros(R,K-1),x2.sqrt()[:,None],N[:,None]**-.5],1)
        if raw:
            aa=hop[:,-1]+wj*x2; dd=wj/N; return T,ap,torch.cat([hop[:,:-1],((aa+dd)/2+torch.sqrt(((aa-dd)/2)**2+wj*wj*x2/N))[:,None]],1)
        return T,ap,torch.linalg.eigvalsh(X+wj[:,None,None]*g[:,:,None]*g[:,None,:])[:,-1]
    if raw: T,ap,con=rec(B,S)
    else: c=rec(B,S)[2]**(-1/(2*k)); B=B*c[:,None,None,None]; S=S*c*c; T,ap,_=rec(B,S)
    OF=(pt[:,:,None,None]*(dg(B)[...,:,None]*dg(B)[...,None,:]+B*B)).sum(1)*(1-torch.eye(K))
    z=[torch.zeros(R,K)]; z[0][:,0]=1
    for r in range(K): z.append(ap(z[-1]))
    jump=S*x2*(1+x2)*z[K-1][:,-1]
    def tail(v,r): # total mass after r more steps (last one may be a jump only if it is step K; handled by caller)
        for _ in range(r): v=ap(v)
        return v
    f=0.
    for r in range(1,K+1):
        f=f+r*(r+1)/2*(z[r].sum(1)+(jump if r==K else 0))
        for i in range(1,r+1):
            for j in range(i+1,r+1):
                Y=B@torch.diag_embed(z[i-1])[:,None]@B; 
                for _ in range(j-i-1):      # sign average of D B D Y D B D: diagonal by T, off-diagonal (i,j) by B_ii B_jj + B_ij^2
                    Y=torch.diag_embed((T[:,None]@dg(Y)[...,None])[...,0])+OF[:,None]*Y
                Y=(pt[:,:,None]*dg(B@Y@B)).sum(1)
                f=f-tail(Y,r-j).sum(1)
                if r==K and j<K: f=f-S*x2*(1+x2)*tail(Y,K-1-j)[:,-1]
    th=(pt*B[:,:,0,0]).sum(1); f=f-2*sum((K-r)*(th**r if r else 1) for r in range(K))
    if raw: return f,con
    return (f,B,p,x2,S,N,z,jump) if out else f
def init(R,k,tau,n,seed):
    torch.manual_seed(seed); K=k-1; u=lambda a,b,*s:torch.empty(*s).uniform_(a,b)
    A=u(-3,0,R,tau,K); O=u(-3,0,R,tau,max(K-1,1))
    for t in range(tau):
        if K>1: i=t%(K-1); A[:,t,i]=u(-1,.7,R); O[:,t,i]=u(-1.5,.5,R)
    return [A,O[:,:,:K-1] if K>1 else torch.zeros(R,tau,0),u(-1,3,R,tau),u(-.35*math.log(n),0,R),u(0,.6*math.log(n),R)]
def opt(P,k,n,IT,lr=.05,tl=60):
    P=[v.detach().clone().requires_grad_() for v in P]; o=torch.optim.Adam(P,lr=lr); s=torch.optim.lr_scheduler.CosineAnnealingLR(o,IT,lr/50); R=len(P[0]); bf=torch.full((R,),-1e18); bp=[v.detach().clone() for v in P]; t0=time.time()
    for _ in range(IT):
        o.zero_grad(); f=model(P,k,n); g=f.detach().nan_to_num(-1e18); u=g>bf; bf=torch.where(u,g,bf)
        for a,v in zip(bp,P): a[u]=v.detach()[u]
        (-(torch.sign(f)*torch.log1p(f.abs())).nan_to_num(0)).sum().backward()
        for v in P:
            if v.grad is not None: v.grad.nan_to_num_(0,0,0)
        o.step(); s.step()
        if time.time()-t0>tl: break
    i=bf.argsort(descending=True); return bf[i],[v[i] for v in bp]
if __name__=="__main__":
    k,tau=map(int,sys.argv[1:3]); L=float(sys.argv[3]); dl=float(sys.argv[4]); seed,IT=map(int,sys.argv[5:7]); T0=time.time(); P=init(256,k,tau,10**L,seed); it=IT; last=None
    while time.time()-T0<45:
        f,P=opt(P,k,10**L,it,tl=30 if last is None else 15); print(f"k={k} tau={tau} log10n={L:.3f} n={10**L:.5g} F={[round(a,4) for a in f[:3].tolist()]}",flush=True)
        if f[0]<=0:
            if last is None or dl<.02: break
            L+=dl; dl/=3; L-=dl; P=last; continue
        last=[v[:12] for v in P]; torch.save((k,10**L,last),f"workspace/s32_scratch/chain_k{k}_t{tau}_s{seed}{os.environ.get("HOP","")}.pt"); P=last; it=max(200,IT//3); L-=dl
