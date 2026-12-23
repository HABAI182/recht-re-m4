"""Second-order gap F for a general S_{m1} x ... x S_{mT} equivariant tuple B on R^p (+) sum_o R^{q_o} x std(m_o), plus two probes phi+-eps y, y in R^p.
F>0 (with Phi^k(I)<1 on V) implies failure of the second inequality for small eps. n=2+sum m_o. Multiplicities are continuous in the search."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ.setdefault(v,"4")
import torch,sys,time,math,itertools
torch.set_default_dtype(torch.float64); torch.set_num_threads(int(os.environ["OMP_NUM_THREADS"])); T=lambda A:A.transpose(-1,-2)
class Fam:
    def __init__(s,k,p,qs): s.k,s.p,s.qs=k,p,qs; s.T=len(qs)
    def init(s,R,seed,sc=.4):
        torch.manual_seed(seed); k,p,qs=s.k,s.p,s.qs; f=lambda *a:torch.randn(*a)*torch.exp(torch.randn(R,*[1]*(len(a)-1)))
        return [f(R,p+q,p+q)*sc for q in qs]+[.1*f(R,q,q) for q in qs]+[.1*f(R,qs[b],qs[b]) for a in range(s.T) for b in range(s.T) if a!=b]+[torch.randn(R,p),torch.randn(R,s.T)]
    def unpack(s,P):
        t=s.T; M=[L@T(L) for L in P[:t]]; N=[L@T(L) for L in P[t:2*t]]; it=iter(P[2*t:-2]); K=[[None if a==b else (lambda L:L@T(L))(next(it)) for b in range(t)] for a in range(t)]
        return M,N,K,P[-2]/P[-2].norm(dim=-1,keepdim=True),torch.softmax(P[-1],-1)
    def X(s,M,N,K,m,n):
        b=M[0].shape[:1]; p=s.p; Xp=torch.eye(p).expand(*b,p,p); Xq=[torch.eye(q).expand(*b,q,q) for q in s.qs]; out=[(Xp,Xq)]
        for _ in range(s.k):
            Yp=0.; Yq=[0.]*s.T
            for a,q in enumerate(s.qs):
                w=(m[:,a]/n)[:,None,None]; ma=m[:,a][:,None,None]
                W=M[a]@torch.cat([torch.cat([Xp,torch.zeros(*b,p,q)],-1),torch.cat([torch.zeros(*b,q,p),Xq[a]],-1)],-2)@M[a]
                Yp=Yp+w*W[:,:p,:p]
                for o in range(s.T):
                    Yq[o]=Yq[o]+w*((W[:,p:,p:]/(ma-1)+(ma-2)/(ma-1)*(N[a]@Xq[a]@N[a])) if o==a else K[a][o]@Xq[o]@K[a][o])
            Xp,Xq=Yp,Yq; out.append((Xp,Xq))
        return out
    def F(s,P,n):
        M,N,K,y,fr=s.unpack(P); m=fr*(n-2); k,p,t=s.k,s.p,s.T
        Z=s.X(M,N,K,m,n)[k]; top=torch.stack([torch.linalg.eigvalsh(Z[0])[:,-1]]+[torch.linalg.eigvalsh(z)[:,-1] for z,q in zip(Z[1],s.qs) if q]).max(0)[0]
        c=(top**(-1/(2*k)))[:,None,None]; M=[a*c for a in M]; N=[a*c for a in N]; K=[[None if a is None else a*c for a in r] for r in K]
        X=s.X(M,N,K,m,n); sj=[torch.einsum('ri,rij,rj->r',y,X[j][0],y) for j in range(k)]
        off=[p+sum(s.qs[:a]) for a in range(t)]; D=p+sum(s.qs); R=len(y)
        Ls=[];Xi=[]
        for a,q in enumerate(s.qs):          # state vector (al, sg_1..sg_T); new = L_a state ; xi = Xi_a state
            In=torch.zeros(R,p+q,D); In[:,:p,:p]=torch.eye(p); Pr=torch.zeros(R,q,D); Pr[:,:,off[a]:off[a]+q]=-torch.eye(q)/(m[:,a]-1)[:,None,None]
            In=torch.cat([In[:,:p],Pr],1); om=M[a]@In; xi=om[:,p:]-N[a]@Pr; rows=[om[:,:p]]
            for o,qo in enumerate(s.qs):
                E=torch.zeros(R,qo,D); E[:,:,off[o]:off[o]+qo]=torch.eye(qo); rows.append(N[a]@E+xi if o==a else K[a][o]@E)
            Ls.append(torch.cat(rows,1)); Xi.append(xi)
        v0=torch.cat([y]+[torch.zeros(R,q) for q in s.qs],-1); St={(0,)*t:(v0[:,:,None]*v0[:,None,:],[torch.zeros(R,q,q) for q in s.qs],v0)}
        s0=[torch.ones(R)]; m0=[torch.ones(R)]
        for j in range(k-1):
            new={}
            for u,(Z2,Q,w) in St.items():
                for a in range(t):
                    pr=(m[:,a]-u[a]).clamp(min=0)/(n-2-j); pp=pr[:,None,None]; u2=u[:a]+(u[a]+1,)+u[a+1:]
                    Z3=pp*(Ls[a]@Z2@T(Ls[a])); w3=pr[:,None]*(Ls[a]@w[:,:,None])[:,:,0]
                    Q3=[pp*((N[a]@Q[o]@N[a]+Xi[a]@Z2@T(Xi[a])) if o==a else K[a][o]@Q[o]@K[a][o]) for o in range(t)]
                    if u2 in new: o_=new[u2]; new[u2]=(o_[0]+Z3,[x+z for x,z in zip(o_[1],Q3)],o_[2]+w3)
                    else: new[u2]=(Z3,Q3,w3)
            St=new; S=0.;MM=0.
            for Z2,Q,w in St.values():
                S=S+Z2[:,:p,:p].diagonal(dim1=-1,dim2=-2).sum(-1); MM=MM+(w[:,:p]*y).sum(-1)
                for o,q in enumerate(s.qs):
                    if q: i=off[o]; S=S+m[:,o]/(m[:,o]-1)*Q[o].diagonal(dim1=-1,dim2=-2).sum(-1)-Z2[:,i:i+q,i:i+q].diagonal(dim1=-1,dim2=-2).sum(-1)/(m[:,o]-1)
            s0.append(S);m0.append(MM)
        return sum((n-1-r)*s0[r]-(n-1)*sj[r] for r in range(k))-2*sum((k-1-r)*m0[r] for r in range(k-1))
    def opt(s,P,n,IT,lr=.03,tl=1e9):
        P=[v.detach().clone().requires_grad_() for v in P]; o=torch.optim.Adam(P,lr=lr); sc=torch.optim.lr_scheduler.CosineAnnealingLR(o,IT,lr/100); R=len(P[-1]); bf=torch.full((R,),-1e18); bp=[v.detach().clone() for v in P]; t0=time.time()
        for _ in range(IT):
            o.zero_grad(); f=s.F(P,n); g=f.detach().nan_to_num(-1e18); u=g>bf; bf=torch.where(u,g,bf)
            for a,v in zip(bp,P): a[u]=v.detach()[u]
            (-(torch.sign(f)*torch.log1p(f.abs())).nan_to_num(0)).sum().backward()
            for v in P:
                if v.grad is not None: v.grad.nan_to_num_(0,0,0)
            o.step(); sc.step()
            if time.time()-t0>tl: break
        i=bf.argsort(descending=True); return bf[i],[v[i] for v in bp]
def descend(fam,P,n,IT,fac,tag,TL,keep=16):
    T0=time.time(); last=None
    while time.time()-T0<TL:
        t0=time.time(); f,P=fam.opt(P,n,IT,tl=TL-(time.time()-T0)); fr=torch.softmax(P[-1][0],-1)*(n-2)
        print(f"{tag} n={n:.6g} F={[round(x,4) for x in f[:3].tolist()]} mult={[round(x,1) for x in fr.tolist()]} {time.time()-t0:.0f}s",flush=True)
        if f[0]<=0: break
        torch.save((n,fam.p,fam.qs,[v[:4] for v in P]),f"workspace/s32_scratch/{tag}.pt"); P=[v[:keep] for v in P]; IT=max(150,IT*2//3) if last is None else IT; last=n; n=n/fac
if __name__=="__main__":
    k,p=map(int,sys.argv[1:3]); qs=tuple(map(int,sys.argv[3].split(","))); n=float(sys.argv[4]); fac=float(sys.argv[5]); R,IT,seed=map(int,sys.argv[6:9])
    fam=Fam(k,p,qs)
    if len(sys.argv)>9: # warm start from s29 'types' checkpoint k3 (2 types + orbit)
        n0,Q=torch.load(sys.argv[9]); LH,LK,LM,LN,y,w=Q; r=LH.shape[0]; rep=lambda v:v.repeat(R//r+1,*[1]*(v.dim()-1))[:R]
        P=fam.init(R,seed); P=[.02*v for v in P]; pp=LH.shape[-1]
        for t in range(LH.shape[1]): P[t][:,:pp,:pp]+=rep(LH[:,t])
        a=fam.T-1; q=qs[a]; ix=list(range(pp))+[p]; P[a][:,torch.tensor(ix)[:,None],torch.tensor(ix)]+=rep(LM); P[-2][:,:pp]+=rep(y); P[-1]=torch.full_like(P[-1],-3.)+.1*torch.randn_like(P[-1]); P[-1][:,:LH.shape[1]]=rep(w[:,:-1]); P[-1][:,a]=rep(w[:,-1]); 
        if n<=0: n=n0
    else: P=fam.init(R,seed)
    descend(fam,P,n,IT,fac,f"orb_k{k}_p{p}_q{''.join(map(str,qs))}_s{seed}",50)
