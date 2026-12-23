"""Cyclic-equivariant search: A_j = U^j A_0 U^{-j}, U = diag(w^charge), each charge with multiplicity mu, A_0 any PSD matrix (real or complex).
E_wo, E_wr commute with U. usage: seconds 'k,n,mu;...' [complex]    (7,7) is the positive control."""
import sys,time,math,itertools,torch
dev="cuda"; torch.set_num_threads(2); TL=float(sys.argv[1]); cf=[tuple(map(int,c.split(","))) for c in sys.argv[2].split(";")]; cx=len(sys.argv)>3
per=TL/len(cf)
for k,n,mu in cf:
    t0=time.time(); g=torch.Generator(device=dev).manual_seed(77*k+n+(5 if cx else 0)); d=n*mu; q=torch.arange(d,device=dev)//mu; same=(q[:,None]==q[None]).float()
    # E_wo[I]: words up to rotation; subsets of Z_n as bitmasks, S(U)=avg_{a in U} A_a S(U\a) A_a ; rotation covariance halves nothing: plain DP
    P=[]; 
    for j in range(1,k+1):
        ss=list(itertools.combinations(range(n),j)); pv={s:i for i,s in enumerate(itertools.combinations(range(n),j-1))}
        P.append((torch.tensor(ss,device=dev).reshape(len(ss),j),torch.tensor([[pv[s[:i]+s[i+1:]] for i in range(j)] for s in ss],device=dev)))
    ph=torch.exp(2j*math.pi*torch.arange(n,device=dev)[:,None,None]*(q[:,None]-q[None])/n).to(torch.complex64)
    R=max(32,min(384,int(4e6/(math.comb(n,min(k,n//2))*k*d*d)))); best=0; nr=0; fr=0; I=torch.eye(d,device=dev,dtype=torch.complex64)
    while time.time()-t0<per:
        dt=torch.complex64 if cx else torch.float32; s0=torch.exp(torch.empty(R,1,1,device=dev).uniform_(-2.5,.3,generator=g))
        L=(torch.eye(d,device=dev,dtype=dt)*torch.rand(R,d,1,generator=g,device=dev)+s0*torch.randn(R,d,d,generator=g,device=dev,dtype=dt)); g0=torch.rand(R,d,generator=g,device=dev)*(torch.rand(R,1,generator=g,device=dev)<.7); L[:,:,0]+=g0; L=L.requires_grad_()
        o=torch.optim.Adam([L],lr=.03); IT=250; sc=torch.optim.lr_scheduler.CosineAnnealingLR(o,IT,1e-3); bb=torch.zeros(R,device=dev)
        for it in range(IT):
            A0=L@L.mH; A0=A0/A0.diagonal(dim1=-1,dim2=-2).real.sum(-1).detach()[:,None,None]*d; A=A0[:,None].to(torch.complex64)*ph
            X=I.expand(R,d,d)
            for _ in range(k): X=(A0.to(torch.complex64)@X@A0.to(torch.complex64))*same
            S=I.expand(R,1,d,d)
            for j,(el,pr) in enumerate(P): B=A[:,el]; S=(B@S[:,pr]@B).sum(2)/(n-j)
            r=torch.linalg.eigvalsh(S.sum(1))[:,-1]/torch.linalg.eigvalsh(X)[:,-1]; bb=torch.maximum(bb,r.detach().nan_to_num(0)); o.zero_grad(); (-r.sum()).backward(); L.grad.nan_to_num_(0,0,0); o.step(); sc.step()
            if time.time()-t0>per*1.2: break
        best=max(best,bb.max().item()); nr+=R; fr+=(bb>1.001).sum().item()
    print(f"k={k} n={n} mult={mu} {'C' if cx else 'R'} restarts={nr} best={best:.6f} n(>1.001)={fr}",flush=True)
