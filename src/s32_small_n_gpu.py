"""Unstructured search: maximise lam_max(E_wo)/lam_max(E_wr) over real PSD n-tuples (or complex), subset recursion.
usage: seconds 'k,n,d,r;k,n,d,r;...' [complex]"""
import sys,time,math,itertools,torch
dev="cuda" if torch.cuda.is_available() else "cpu"; TL=float(sys.argv[1]); cf=[tuple(map(int,c.split(","))) for c in sys.argv[2].split(";")]; cx=len(sys.argv)>3
torch.set_num_threads(4)
def plan(n,k):
    idx={(): 0}; P=[]
    for j in range(1,k+1):
        ss=list(itertools.combinations(range(n),j)); prev={s:i for i,s in enumerate(itertools.combinations(range(n),j-1))}
        P.append((torch.tensor([list(s) for s in ss],device=dev),torch.tensor([[prev[s[:i]+s[i+1:]] for i in range(j)] for s in ss],device=dev)))
    return P
def lmax(X): return torch.linalg.eigvalsh(X)[...,-1]
def ratio(A,k,P):
    n,d=A.shape[1],A.shape[-1]; I=torch.eye(d,device=dev,dtype=A.dtype)
    X=I.expand(len(A),d,d)
    for _ in range(k): X=(A@X[:,None]@A).mean(1)
    S=I.expand(len(A),1,d,d)
    for j,(el,pr) in enumerate(P):
        B=A[:,el]; S=(B@S[:,pr]@B).sum(2)/(n-j)        # average over orders inside a subset
    return lmax(S.sum(1))/lmax(X)
per=TL/len(cf)
for k,n,d,r in cf:
    t0=time.time(); g=torch.Generator(device=dev).manual_seed(1000*k+n); P=plan(n,k); R=max(16,min(256,int(6e6/(math.comb(n,k)*k*d*d)))); best=0; nr=0; hist=[]
    while time.time()-t0<per:
        dt=torch.complex64 if cx else torch.float32
        L=torch.randn(R,n,d,r,generator=g,device=dev,dtype=dt)*torch.exp(.5*torch.randn(R,n,1,1,generator=g,device=dev)); L=L.requires_grad_()
        o=torch.optim.Adam([L],lr=.05); IT=400; s=torch.optim.lr_scheduler.CosineAnnealingLR(o,IT,1e-3)
        for it in range(IT):
            A=L@L.mH; A=A/A.detach().norm(dim=(-1,-2)).mean(1)[:,None,None,None]; q=ratio(A,k,P); o.zero_grad(); (-q.sum()).backward(); L.grad.nan_to_num_(0,0,0); o.step(); s.step()
            if time.time()-t0>per*1.3: break
        q=q.detach().nan_to_num(0); best=max(best,q.max().item()); nr+=R; hist.append(torch.quantile(q,.5).item())
    print(f"k={k} n={n} d={d} r={r} {'C' if cx else 'R'} restarts={nr} best={best:.6f} median={hist[-1]:.4f} last_it={it}",flush=True)
