"""k>=4: start the orbit optimiser from the explicit optimum. usage: k T(types H) n fac R IT seed noise [p]"""
import sys; sys.path.insert(0,"src")
from s32_orbits import *; import s32_explicit_opt as X
k,t=map(int,sys.argv[1:3]); n=float(sys.argv[3]); fac=float(sys.argv[4]); R,IT,seed=map(int,sys.argv[5:8]); nz=float(sys.argv[8]); K=k-1; p=int(sys.argv[9]) if len(sys.argv)>9 else K
n0,Q=torch.load(f"workspace/s32_scratch/ex_k{k}.pt"); f,(lam,y,g,b2,N)=X.Fex(Q[0],Q[1],None,Q[2],Q[3],Q[4],n0,k); lam,y,g,b2,N=lam[0].detach(),y[0].detach(),g[0].detach(),b2[0].item(),N[0].item()
torch.manual_seed(seed); fam=Fam(k,p,(0,)*t+(1,)); P=fam.init(R,seed); P=[nz*.1*v for v in P]
for a in range(t): P[a][:,range(K),range(K)]+=(lam+1e-6).sqrt()
b=b2**.25; P[t][:,:K,0]+=g*b; P[t][:,p,0]+=b; P[-2][:,:K]+=y
w=torch.tensor([(n0-2-N)/t]*t+[N]).log(); P[-1]=w+nz*torch.randn(R,t+1)
for i in list(range(t+1))+[-2]: P[i]=P[i]*torch.exp(nz*torch.randn_like(P[i]))
print("start F",fam.F(P,n0).max().item(),"explicit",f[0].item(),"n0",n0)
descend(fam,P,n or n0,IT,fac,f"warm_k{k}_t{t}_p{p}_s{seed}",50)
