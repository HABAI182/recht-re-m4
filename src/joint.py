import pickle, sys, time
from center import *
GRID=[4,5,6,7,8,9,10,12,14,17,20,25,32,45,70,120,300,1000,10000]
def basis_eval(ans,free,nv):
    """matrix: params = P(nv) @ coeffs"""
    rows=[];k=0;tot=sum(len(ans[f.name]) for f in free)
    P=np.zeros((len(free),tot))
    for a,f in enumerate(free):
        for e in ans[f.name]: P[a,k]=float(nv)**e;k+=1
    return P
def fast(blocks):
    L=[(nm,sp.lambdify(n,C0.tolist(),'math'),[sp.lambdify(n,C.tolist(),'math') for C in Cs]) for nm,C0,Cs in blocks]
    def f(nv):
        nv=float(nv);o=[]
        for nm,c,cs in L:
            if nv<=4.3 and nm=='A1_sym2':continue
            g=lambda F:np.array(F(nv),float)
            o.append((nm,g(c),np.array([g(C) for C in cs])))
        return o
    return f
def joint(nums,ans,free,D,fix={}):
    tot=sum(len(ans[f.name]) for f in free)
    names=[(f.name,e) for f in free for e in ans[f.name]]
    rows=[];b=[];cones=[]
    for nv,num in nums.items():
        P=basis_eval(ans,free,nv)
        for (nm,C0,Cs),d in zip(num,D[nv]):
            s=1/np.sqrt(d);k=len(C0)
            CC=np.tensordot(P.T,Cs,1)*np.outer(s,s); c0=C0*np.outer(s,s)
            for j in range(k):
                for i in range(j+1):
                    f=1 if i==j else 2**.5
                    rows.append(list(-f*CC[:,i,j])+[1.0*(i==j)]);b.append(f*c0[i,j])
            cones.append(clarabel.PSDTriangleConeT(k))
    ez=0
    for i,nm in enumerate(names):
        if nm in fix:
            pass
    R=np.array(rows);b=np.array(b)
    fi=[i for i,nm in enumerate(names) if nm in fix]; fr=[i for i in range(tot) if i not in fi]
    if fi: b=b-R[:,fi]@np.array([float(fix[names[i]]) for i in fi])
    R=R[:,fr+[tot]]
    sc=np.abs(R).max(0); R=R/sc
    st=clarabel.DefaultSettings();st.verbose=False;st.time_limit=20
    q=np.zeros(len(fr)+1);q[-1]=-1/sc[-1]
    sol=clarabel.DefaultSolver(sparse.csc_matrix((len(q),)*2),q,sparse.csc_matrix(R),b,cones,st).solve()
    x=np.array(sol.x)/sc
    c=np.zeros(tot);c[fr]=x[:-1]
    for i in fi:c[i]=float(fix[names[i]])
    return x[-1],names,c,str(sol.status)
def diagD(nums,ans,free,c):
    D={}
    for nv,num in nums.items():
        x=basis_eval(ans,free,nv)@c
        D[nv]=[np.maximum(np.abs(np.diag(C0+np.tensordot(x,Cs,1))),1e-3) for _,C0,Cs in num]
    return D
def fit(free,nums,ans):
    pts=[4,5,6,7,8,10,14,20,25,32]
    X={nv:center(nums[nv],len(free))[1] for nv in pts}
    A=[];y=[]
    for nv in pts:
        P=basis_eval(ans,free,nv)
        for a in range(len(free)):
            w=1/(abs(X[nv][a])+.3); A.append(P[a]*w);y.append(X[nv][a]*w)
    return np.linalg.lstsq(np.array(A),np.array(y),rcond=None)[0]
ANS={1:{'A1s_03':[2,1,0,-1],'A0q_00':[2,1,0,-1],'A0s_00':[1,0,-1],'A0t_11':[0,-1,-2],'W':[0,-1,-2]},
    -1:{'A0t_01':[0,-1,-2],'A1t_11':[1,0,-1],'A1t_04':[1,0,-1],'A1s_03':[2,1,0,-1],'A0q_00':[2,1,0,-1],'A0s_01':[1,0,-1],'A0s_00':[1,0,-1],'A0t_11':[0,-1,-2],'W':[0,-1,-2]}}
def reparam(free,blocks):
    # A1t_44 = n*A0t_11 + W/n
    nm=[f.name for f in free]; a=nm.index('A0t_11'); b=nm.index('A1t_44')
    nb=[]
    for name,C0,Cs in blocks:
        Cs=list(Cs); Cs[a]=(Cs[a]+n*Cs[b]).applyfunc(sp.factor); Cs[b]=(Cs[b]/n).applyfunc(sp.factor); nb.append((name,C0,Cs))
    fr=list(free); fr[b]=sp.Symbol('W'); return fr,nb
def load(sign):
    free,blocks,ex=pickle.load(open('workspace/setup_%s.pkl'%('U' if sign>0 else 'L'),'rb'))
    free,blocks=reparam(free,blocks)
    f=fast(blocks); return free,blocks,ex,{nv:f(nv) for nv in GRID}
if __name__=='__main__':
    for sign in (1,-1):
        free,blocks,ex,nums=load(sign); ans=ANS[sign]
        c=fit(free,nums,ans); D=diagD(nums,ans,free,c)
        for it in range(int(os.environ.get('IT','4'))):
            t,names,c,st=joint(nums,ans,free,D)
            print(sign,it,'t=%.4f'%t,st,flush=True)
            if not np.isfinite(t) or t<0.002:break
            D=diagD(nums,ans,free,c)
        print({k:round(v,4) for k,v in zip(names,c)},flush=True)
        # per-n min eig
        for nv in GRID:
            x=basis_eval(ans,free,nv)@c
            print(nv,[ '%s %.3f'%(nm,np.linalg.eigvalsh((M:=C0+np.tensordot(x,Cs,1))/np.sqrt(np.abs(np.outer(np.diag(M),np.diag(M)))))[0]) for nm,C0,Cs in nums[nv]],flush=True)
