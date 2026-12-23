"""Explicit family (M copies of phi phi^T+H, N matrices phi phi^T+beta^2-type jumps (g+e_r)(g+e_r)^T, two probes phi+-eps y):
minimise n such that the second-order gap F is positive.  usage: k IT seed logn0 dlog"""
import os,sys,time,math
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ.setdefault(v,"4")
import torch
torch.set_default_dtype(torch.float64); torch.set_num_threads(4)
def Fex(ll,ly,sg,lx,lb,lp,n,k):
    """ll log lam (R,K), y=sg*exp(ly), g scale lx, beta exp(lb), p=N/n=sigmoid"""
    K=k-1; lam=torch.exp(ll); y=torch.exp(ly); y=y/y.norm(dim=-1,keepdim=True)
    p=torch.sigmoid(lp); N=p*n; M=n-2-N; h=M/n; b2=torch.exp(2*lb)
    V=torch.stack([lam**j*y for j in range(K)],-2)          # rows H^j y
    e=torch.zeros(K); e[-1]=1
    g=torch.linalg.solve(V,e.expand(len(ll),K)); g=g/g.norm(dim=-1,keepdim=True)*torch.exp(lx)[:,None]
    def om(lam,b2):
        S=b2*p; G=[(g*g*lam**i).sum(-1) for i in range(2*k)]
        w=[1+G[0]]; kap=G[0]**2+(2*G[0]+1)/N
        for j in range(1,k):
            w.append(h**j*G[2*j]+S*kap*w[j-1]+sum(h**i*S*G[i]**2*w[j-1-i] for i in range(1,j)))
        R=len(ll); X=torch.zeros(R,K+1,K+1); 
        X[:,:K,:K]=torch.diag_embed(h[:,None]**k*lam**(2*k))
        gg=torch.cat([g,N[:,None]**-.5],-1); X=X+(S*w[k-1])[:,None,None]*gg[:,:,None]*gg[:,None,:]
        for i in range(1,k):
            v=torch.cat([lam**i*g,torch.zeros(R,1)],-1); X=X+(h**i*S*w[k-1-i])[:,None,None]*v[:,:,None]*v[:,None,:]
        return torch.maximum(torch.linalg.eigvalsh(X)[:,-1],S*w[k-1]/N)
    t=om(lam,b2)**(-1/(2*k)); lam=lam*t[:,None]; b2=b2*t*t; S=b2*p
    f=0.
    for r in range(K+1):
        lr=sum(torch.log1p(-i/M)-math.log1p(-(i+2)/n) for i in range(r)) if r else 0*p
        hr=h**r; h0=hr*torch.exp(lr); d=hr*((n-1)*torch.expm1(lr)-r*torch.exp(lr))
        f=f+d*(lam**(2*r)*y*y).sum(-1)
        if r<K: f=f-2*(K-r)*h0*(lam**r*y*y).sum(-1)
        if r==K-1: f=f+hr*(n*torch.expm1(lr)+1)*S*(1+(g*g).sum(-1))*(g*lam**(K-1)*y).sum(-1)**2
    return f,(lam,y,g,b2,N)
def start(k,R,n,seed=0):
    torch.manual_seed(seed); K=k-1; i=torch.arange(1,K+1.); l=torch.tensor([2*math.factorial(K)**2/math.factorial(K-j)/math.factorial(K+j) for j in range(1,K+1)])
    ll=-2*torch.log(i)-torch.empty(R,1).uniform_(.3,2)+.2*torch.randn(R,K); ly=.5*(torch.log(l)+ll)+.2*torch.randn(R,K)
    return [ll,ly,torch.empty(R).uniform_(-.45*math.log(n),0),torch.empty(R).uniform_(0,.5*math.log(n)),torch.empty(R).uniform_(-4,0)]
def run(P,n,k,IT,lr=.03):
    P=[v.detach().clone().requires_grad_() for v in P]; o=torch.optim.Adam(P,lr=lr); s=torch.optim.lr_scheduler.CosineAnnealingLR(o,IT,lr/100)
    R=len(P[0]); bf=torch.full((R,),-1e18); bp=[v.detach().clone() for v in P]
    for _ in range(IT):
        o.zero_grad(); f,_a=Fex(P[0],P[1],None,P[2],P[3],P[4],n,k); g=f.detach().nan_to_num(-1e18); u=g>bf; bf=torch.where(u,g,bf)
        for a,v in zip(bp,P): a[u]=v.detach()[u]
        (-(torch.sign(f)*torch.log1p(f.abs())).nan_to_num(0)).sum().backward()
        for v in P: v.grad.nan_to_num_(0,0,0)
        o.step(); s.step()
    i=bf.argsort(descending=True); return bf[i],[v[i] for v in bp]
if __name__=="__main__":
    k,IT,seed=map(int,sys.argv[1:4]); L=float(sys.argv[4]); dl=float(sys.argv[5]); P=start(k,256,10**L,seed); T0=time.time(); it=IT
    while time.time()-T0<45:
        n=10**L; f,P=run(P,n,k,it); print(f"k={k} log10 n={L:.3f} n={n:.4g} F={f[:3].tolist()}",flush=True)
        if f[0]<=0: break
        torch.save((n,[v[:4] for v in P]),f"workspace/s32_scratch/ex_k{k}.pt"); P=[v[:16] for v in P]; it=IT//2; L-=dl
    n,P=torch.load(f"workspace/s32_scratch/ex_k{k}.pt"); f,q=Fex(P[0],P[1],None,P[2],P[3],P[4],n,k); print([v[0].tolist() if v.dim()>1 else v[0].item() for v in q])
