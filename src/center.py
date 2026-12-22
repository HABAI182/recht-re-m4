"""affine-in-parameters reduced blocks and analytic centres per n"""
from param2 import *
import numpy as np, pickle, clarabel
from scipy import sparse
kv=[1,(n-1)/n,(n-1)/n**2,(n-1)/n**2,(n-1)*(n-2)/n**2]
ker=lambda g:[sum(g[('A1_triv',min(i,j),max(i,j))]*kv[j] for j in range(5)) for i in range(5)]
cv=[0,1,-1,1,-1]
kers=lambda g:[sum(g[('A1_std',min(i,j),max(i,j))]*cv[j] for j in range(5)) for i in range(5)]
def setup(sign):
    B,g,s,free=reduced(sign,(lambda g:ker(g)+kers(g)) if sign==1 else kers)
    blocks=[]
    for name,T,M in B:
        idx=list(range(len(T)))
        if name=='A1_std': idx=[0,1,2,3]
        if name=='A1_triv' and sign==1: idx=[1,2,3,4]
        E=sp.Matrix(len(idx),len(idx),lambda a,b: s.get(g[(name,min(idx[a],idx[b]),max(idx[a],idx[b]))],g[(name,min(idx[a],idx[b]),max(idx[a],idx[b]))]))
        E=E.applyfunc(sp.expand)
        C0=E.subs({f:0 for f in free}).applyfunc(sp.factor)
        Cs=[E.applyfunc(lambda e:sp.factor(e.coeff(f))) for f in free]
        blocks.append((name,C0,Cs))
    return free,blocks,(B,g,s)
def numeric(blocks,nv):
    out=[]
    for name,C0,Cs in blocks:
        if nv==4 and name=='A1_sym2': continue
        f=lambda M:np.array(M.subs(n,nv).tolist(),float)
        out.append((name,f(C0),np.array([f(C) for C in Cs])))
    return out
def center(num,nf):
    # phase 1: max t, M>=tD ; then Newton for logdet
    x=None
    rows=[];b=[];cones=[]
    for name,C0,Cs in num:
        k=len(C0)
        for j in range(k):
            for i in range(j+1):
                f=1 if i==j else 2**.5
                rows.append([-f*C[i,j] for C in Cs]+[1.0*(i==j)]); b.append(f*C0[i,j])
        cones.append(clarabel.PSDTriangleConeT(k))
    st=clarabel.DefaultSettings(); st.verbose=False
    rows.append([0]*nf+[1.0]); b.append(1.0); cones.append(clarabel.NonnegativeConeT(1))
    sol=clarabel.DefaultSolver(sparse.csc_matrix((nf+1,nf+1)),np.array([0]*nf+[-1.0]),sparse.csc_matrix(np.array(rows)),np.array(b),cones,st).solve()
    x=np.array(sol.x)[:nf]; t=sol.x[nf]
    if t<=0: return t,None
    def F(x):
        v=0
        for _,C0,Cs in num:
            M=C0+np.tensordot(x,Cs,1)
            try:L=np.linalg.cholesky(M)
            except Exception:return np.inf
            v-=2*np.log(np.diag(L)).sum()
        return v
    for it in range(100):
        gr=np.zeros(nf);H=np.zeros((nf,nf))
        for _,C0,Cs in num:
            Mi=np.linalg.inv(C0+np.tensordot(x,Cs,1)); Q=[Mi@C for C in Cs]
            for a in range(nf):
                gr[a]-=np.trace(Q[a])
                for c in range(nf): H[a,c]+=np.sum(Q[a]*Q[c].T)
        dx=-np.linalg.lstsq(H,gr,rcond=None)[0]; dec=-gr@dx
        if dec<1e-10:break
        s=1/(1+dec**.5) if dec>.1 else 1
        while F(x+s*dx)==np.inf: s/=2
        x=x+s*dx
    return t,x
if __name__=='__main__':
    for sign in (1,-1):
        free,blocks,_=setup(sign)
        pickle.dump((free,blocks,_),open('workspace/setup_%s.pkl'%('U' if sign>0 else 'L'),'wb'))
        print('sign',sign,[f.name for f in free],flush=True)
        for nv in (4,5,6,7,8,10,14,20,40,100,400):
            t,x=center(numeric(blocks,nv),len(free))
            print(nv,'t=%.3g'%t,None if x is None else np.array2string(x,precision=4,suppress_small=False),flush=True)
