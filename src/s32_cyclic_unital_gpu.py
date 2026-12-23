"""Cyclic-equivariant search started on the unital slice sum A_j^2 = nI (A_0 = sqrt(C), C a random correlation matrix of low rank or partial strength),
followed by ascent of lam_max(E_wo)/lam_max(E_wr) over all A_0 >= 0. Charges each with multiplicity mu. usage: seconds 'k,n,mu;..' R|C seed"""
import sys,time,math,itertools,torch
dev="cuda"; torch.set_num_threads(2); TL=float(sys.argv[1]); cf=[tuple(map(int,c.split(","))) for c in sys.argv[2].split(";")]; cx=sys.argv[3]=="C"; seed=int(sys.argv[4])
per=TL/len(cf); c64=torch.complex64
def pw(C,a): w,v=torch.linalg.eigh(C); return (v*w.clamp(min=0)[:,None]**a)@v.mH
for k,n,mu in cf:
    t0=time.time(); g=torch.Generator(device=dev).manual_seed(seed*1000+77*k+n); d=n*mu; q=torch.arange(d,device=dev)//mu; same=(q[:,None]==q[None]).float(); P=[]
    for j in range(1,k+1):
        ss=list(itertools.combinations(range(n),j)); pv={s:i for i,s in enumerate(itertools.combinations(range(n),j-1))}
        P.append((torch.tensor(ss,device=dev).reshape(len(ss),j),torch.tensor([[pv[s[:i]+s[i+1:]] for i in range(j)] for s in ss],device=dev)))
    ph=torch.exp(2j*math.pi*torch.arange(n,device=dev)[:,None,None]*(q[:,None]-q[None])/n).to(c64); I=torch.eye(d,device=dev,dtype=c64)
    R=max(32,min(512,int(6e6/(math.comb(n,min(k,n//2))*k*d*d)))); best=st=0; nr=fr=0; dt=c64 if cx else torch.float32
    def rat(A0):
        A0=A0.to(c64); A=A0[:,None]*ph; X=I.expand(len(A0),d,d)
        for _ in range(k): X=(A0@X@A0)*same
        S=I.expand(len(A0),1,d,d)
        for j,(el,pr) in enumerate(P): B=A[:,el]; S=(B@S[:,pr]@B).sum(2)/(n-j)
        return torch.linalg.eigvalsh(S.sum(1))[:,-1]/torch.linalg.eigvalsh(X)[:,-1]
    while time.time()-t0<per:
        pool=[]                                                      # keep the best of many random unital starts
        for _ in range(6):
            r=int(torch.randint(1,d+1,(1,),generator=g,device=dev)); G=torch.randn(R,d,r,generator=g,device=dev,dtype=dt)*torch.exp(.8*torch.randn(R,d,1,generator=g,device=dev)); G[:,:,0]+=torch.randn(R,1,generator=g,device=dev)
            G=G/G.norm(dim=-1,keepdim=True); C=G@G.mH; H=C-torch.eye(d,device=dev)
            if _%2: H=H*0; z=torch.randn(R,d,generator=g,device=dev,dtype=dt)*(.03 if _>1 else 1)+1; z[:,0]=0; z=z/z.norm(dim=-1,keepdim=True); H[:,0,:]=z.conj(); H[:,:,0]=z; H[:,0,0]=0
            t=(.999 if _%2 else 1)/(-torch.linalg.eigvalsh(H)[:,0]).clamp(min=1e-3); C=torch.eye(d,device=dev)+t[:,None,None]*H
            f=rat(pw(C,.5)).nan_to_num(0); pool.append((f,pw(C,.25)))
        f=torch.cat([a for a,_ in pool]); L=torch.cat([b for _,b in pool]); i=f.argsort(descending=True)[:R]; st=max(st,f[i[0]].item()); L=(L[i]+1e-3*torch.randn(R,d,d,generator=g,device=dev,dtype=dt)).requires_grad_()
        o=torch.optim.Adam([L],lr=.004); IT=150; bb=torch.zeros(R,device=dev)
        for it in range(IT):
            r=rat(L@L.mH); bb=torch.maximum(bb,r.detach().nan_to_num(0)); o.zero_grad(); (-r.sum()).backward(); L.grad.nan_to_num_(0,0,0); o.step()
            if time.time()-t0>per*1.2: break
        best=max(best,bb.max().item()); nr+=R; fr+=(bb>1.001).sum().item()
    print(f"k={k} n={n} mult={mu} {'C' if cx else 'R'} starts={nr} best_start={st:.5f} best={best:.6f} n(>1.001)={fr}",flush=True)
