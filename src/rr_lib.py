"""Recht-Re library (torch, batched). A: (...,n,d,d) Hermitian PSD. S_m = sum over distinct m-tuples."""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS","1")
import itertools, math, torch
def c_n(n,m=4): return math.perm(n,m)/n**m
def S_direct(A,m):
    S=torch.zeros_like(A[...,0,:,:])
    for t in itertools.permutations(range(A.shape[-3]),m):
        W=A[...,t[0],:,:]
        for i in t[1:]: W=W@A[...,i,:,:]
        S=S+W
    return S
def S_dp(A,m,row=False):
    """subset DP; row=True returns only the first row e_1^* S_m"""
    n,d=A.shape[-3],A.shape[-1]; I=torch.eye(d,dtype=A.dtype,device=A.device).expand(*A.shape[:-3],d,d)
    F={0:I[...,:1,:] if row else I}
    for k in range(1,m+1):
        G={}
        for s in itertools.combinations(range(n),k):
            mask=sum(1<<i for i in s); G[mask]=sum(F[mask^(1<<i)]@A[...,i,:,:] for i in s)
        F=G
    return sum(F.values())
def S4_fast(A):
    """Moebius inversion over the 15 set partitions; O(n^2) products"""
    P=A.sum(-3); A2=A@A; B2=A2.sum(-3); B3=(A2@A).sum(-3); B4=(A2@A2).sum(-3)
    X=lambda M:(A@M.unsqueeze(-3)@A).sum(-3)
    XP=X(P); P2=P@P
    inner=torch.einsum('...jab,...ibc,...jcd->...iad',A,A,A) if A.shape[-3]<=8 else torch.stack([X(A[...,i,:,:]) for i in range(A.shape[-3])],-3)
    Y=(A@inner).sum(-3)
    pairs=B2@P2+P@B2@P+P2@B2+XP@P+P@XP+X(P2)
    dbl=B2@B2+Y+X(B2)
    trip=B3@P+P@B3+(A2@P.unsqueeze(-3)@A).sum(-3)+(A@P.unsqueeze(-3)@A2).sum(-3)
    return P2@P2-pairs+dbl+2*trip-6*B4
def ratios(A,m=4):
    n=A.shape[-3]; S=S4_fast(A) if m==4 else S_dp(A,m)
    S=(S+S.mH)/2; w=torch.linalg.eigvalsh(S); N=torch.linalg.eigvalsh(A.sum(-3))[...,-1]**m*c_n(n,m)
    return w[...,-1]/N,-w[...,0]/N
def rand_psd(shape,n,d,r,cplx,gen=None,device='cpu',dtype=torch.float64):
    dt=torch.complex128 if cplx else dtype
    L=torch.randn(*shape,n,d,r,dtype=dt,device=device,generator=gen); return L@L.mH
def _test():
    torch.manual_seed(0)
    for cplx in (0,1):
        for n,d,r in ((4,3,3),(5,4,1),(6,2,2),(9,3,2)):
            A=rand_psd((),n,d,r,cplx); A=A/torch.linalg.eigvalsh(A.sum(0))[-1]
            D=S_direct(A,4); e1=(S4_fast(A)-D).abs().max().item(); e2=(S_dp(A,4)-D).abs().max().item()
            assert max(e1,e2)<1e-14,(e1,e2); assert (D-D.mH).abs().max()<1e-14
            if n<=6 and n>=5:
                e3=(S_dp(A,5)-S_direct(A,5)).abs().max().item(); assert e3<1e-14
                assert (S_dp(A,5,row=True)-S_direct(A,5)[:1]).abs().max()<1e-14
    n,d=6,3; V=torch.randn(d,n,dtype=torch.complex128); V=V/torch.linalg.matrix_norm(V,2); G=V.mH@V
    M=torch.zeros(n,n,dtype=G.dtype)
    for i,j,k,l in itertools.permutations(range(n),4): M[i,l]+=G[i,j]*G[j,k]*G[k,l]
    A=torch.stack([V[:,i:i+1]@V[:,i:i+1].mH for i in range(n)]); assert (V@M@V.mH-S_direct(A,4)).abs().max()<1e-14
    Z=[[[.5,0],[0,0]],[[0,0],[0,.5]],[[.25,-.25],[-.25,.25]],[[.25,.25],[.25,.25]]]
    Z=torch.tensor(Z,dtype=torch.float64); assert (S4_fast(Z)+torch.eye(2)/16).abs().max()<1e-15
    print('rr_lib tests passed (errors < 1e-14); Zhao quadruple: R+,R- =',[float(x) for x in ratios(Z)])
if __name__=='__main__': _test()
