"""Independent exact verifier: reads ONLY m5_certificate_exact.json / m5_ldlt_exact.json, imports nothing from src/.
usage: m5_verify_cert.py U|L  symbolic | psd | brute N | numeric"""
import os; os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
import json,sys,time,itertools
from fractions import Fraction as Fr
import sympy as sp
T0=time.time(); sg,job=sys.argv[1:3]; eps=1 if sg=='U' else -1
n,s=sp.symbols('n s'); DOC=json.load(open('workspace/m5_certificate_exact.json'))['gram'][sg]
P=lambda t: sp.sympify(t,locals={'n':n})
def finish(ok,msg): print(sg,job,*sys.argv[3:],'PASS' if ok else 'FAIL',msg,'%.1fs'%(time.time()-T0),flush=True); sys.exit(0 if ok else 1)
def pattern(T,w,k):
    """letters map of type T matching word w with letter 1 -> k, others distinct and != k; else None"""
    if len(T)!=len(w): return None
    m={}
    for t,a in zip(T,w):
        if t=='1':
            if a!=k: return None
        else:
            if a==k or m.setdefault(t,a)!=a: return None
    return m if len(set(m.values()))==len(m) else None
def symbolic():
    """coefficient of EVERY word (length<=5, up to relabelling; no reversal reduction), n symbolic"""
    R=sp.QQ.frac_field(n); G={b:[[R.from_sympy(P(e)) for e in r] for r in DOC[b]['gram']] for b in DOC}; Nn=R.from_sympy(n); one=R.one
    def pair(k,u,v):   # coefficient of u (x) v in the Gram form of the k-block, u,v = words left(as g) and right
        nm='A0' if k==0 else 'A1'; N=Nn if k==0 else Nn-1; tot=R.zero
        b=DOC[nm+'_triv']; mu=[i for i,T in enumerate(b['types']) if pattern(T,u,k) is not None]; mv=[i for i,T in enumerate(b['types']) if pattern(T,v,k) is not None]
        for i in mu:
            for j in mv: tot+=G[nm+'_triv'][i][j]
        b=DOC[nm+'_std']; mu=[(i,m['x']) for i,T in enumerate(b['types']) if (m:=pattern(T,u,k)) is not None]; mv=[(i,m['x']) for i,T in enumerate(b['types']) if (m:=pattern(T,v,k)) is not None]
        for i,x in mu:
            for j,z in mv: tot+=G[nm+'_std'][i][j]*((one if x==z else R.zero)-one/N)/(N-1)
        if len(u)==2==len(v) and len(set(u))==2==len(set(v)) and k not in u and k not in v:
            c=len(set(u)&set(v)); cnt={2:8*(N-2)*(N-3),1:-8*(N-3),0:16*one}[c]
            tot+=G[nm+'_sym2'][0][0]*cnt/(N*(N-1)*(N-2)*(N-3))
        return tot if k==0 else tot/Nn
    words=[()]; 
    for L in range(1,6):
        def rec(w,m):
            if len(w)==L: words.append(tuple(w)); return
            for a in range(1,m+2): rec(w+[a],max(m,a))
        rec([],0)
    bad=[]; c=R.from_sympy(n*(n-1)*(n-2)*(n-3)*(n-4)/n**5)
    for w in words:
        t=R.zero
        for p in range(len(w)+1):             # A_0 = 1 - sum A_i :  +u^*v
            if p<=2 and len(w)-p<=2: t+=pair(0,w[:p][::-1],w[p:])
        for p in range(len(w)):               # middle letter w[p]
            if p<=2 and len(w)-p-1<=2: u,v=w[:p][::-1],w[p+1:]; t+=pair(w[p],u,v)-pair(0,u,v)
        want=c if w==() else (R.from_sympy(sp.Integer(-eps)) if w==(1,2,3,4,5) else R.zero)
        if t!=want: bad.append(w)
    finish(not bad,'%d word patterns (all words of length<=5), bad=%s'%(len(words),bad[:3]))
def psd():
    ok=True; msg=[]
    LD=json.load(open('workspace/m5_ldlt_exact.json'))[sg]; F=sp.QQ.frac_field(n)
    from sympy.polys.matrices import DomainMatrix as DM
    def pos(e):
        a,b=sp.fraction(sp.cancel(e)); out=[]
        for q in (a,b):
            co=sp.Poly(sp.expand(q.subs(n,s+6)),s).all_coeffs()
            if min(co)>=0 and co[-1]>0: out.append(1)
            elif max(co)<=0 and co[-1]<0: out.append(-1)
            else: return False
        return out[0]==out[1]
    dm=lambda M:DM([[F.from_sympy(P(e)) for e in r] for r in M],(len(M),len(M[0])),F)
    for b,d in DOC.items():
        X=dm(d['gram']); k=len(d['types']); ok&=X==X.transpose(); idx=d['pd_index']
        if d['kernel']:
            v=[P(e) for e in d['kernel']]; ok&=(X*dm([[str(e)] for e in v])).is_zero_matrix; miss=set(range(k))-set(idx); ok&=len(miss)==1 and v[miss.pop()]!=0
        else: ok&=idx==list(range(k))
        Y=X.extract(idx,idx); mins=[F.to_sympy(Y.extract(list(range(m)),list(range(m))).det()) for m in range(1,len(idx)+1)]
        r=all(pos(q) for q in mins); ok&=r
        L=dm(LD[b]['L']); D=[P(e) for e in LD[b]['D']]; Dm=dm([[str(D[i]) if i==j else '0' for j in range(len(D))] for i in range(len(D))])
        z=L*Dm*L.transpose()==Y; ok&=z; dp=all(sp.cancel(D[i]-mins[i]/(mins[i-1] if i else 1))==0 for i in range(len(D))); ok&=dp
        msg.append('%s:minors>0=%s,LDLT=%s'%(b,r,z and dp))
    # negative control: at n=5 the inequality L5 is false, so L cannot stay PSD there
    if sg=='L':
        neg=any(any(sp.Matrix([[P(e).subs(n,5) for e in r] for r in d['gram']]).extract(d['pd_index'],d['pd_index'])[:m,:m].det()<0 for m in range(1,len(d['pd_index'])+1)) for d in DOC.values()); ok&=neg; msg.append('n=5 control: not PSD=%s'%neg)
    finish(ok,'; '.join(msg))
def brute(nv):
    G={b:[[Fr(str(P(e).subs(n,nv))) for e in r] for r in d['gram']] for b,d in DOC.items()}; tot={}
    def acc(u,v,k,c):
        if c==0: return
        for a,x in u.items():
            for b,y in v.items():
                t=c*x*y
                if k: w=a[::-1]+(k,)+b; tot[w]=tot.get(w,0)+t
                else:
                    w=a[::-1]+b; tot[w]=tot.get(w,0)+t
                    for i in range(1,nv+1): w=a[::-1]+(i,)+b; tot[w]=tot.get(w,0)-t
    for k in range(nv+1):
        nm='A1' if k else 'A0'; wt=Fr(1,nv) if k else Fr(1); O=[i for i in range(1,nv+1) if i!=k]; N=len(O); W=[w for l in range(3) for w in itertools.product(range(1,nv+1),repeat=l)]
        ty=DOC[nm+'_triv']['types']; E=[{w:1 for w in W if pattern(T,w,k) is not None} for T in ty]; g=G[nm+'_triv']
        for i in range(len(ty)):
            for j in range(len(ty)): acc(E[i],E[j],k,wt*g[i][j])
        ty=DOC[nm+'_std']['types']; g=G[nm+'_std']; H=[]
        for x in O:
            row=[]
            for T in ty: row.append({w:Fr(int(m['x']==x))-Fr(1,N) for w in W if (m:=pattern(T,w,k)) is not None})
            H.append(row)
        for row in H:
            for j in range(len(ty)):
                c={}                                  # sum_i G_ij h_i
                for i in range(len(ty)):
                    for w,y in row[i].items(): c[w]=c.get(w,0)+g[i][j]*y
                acc(c,row[j],k,wt/(N-1))
        q=G[nm+'_sym2'][0][0]; Q={}
        for x,y,z,w in itertools.permutations(O,4):
            f={}
            for a,ca in ((x,1),(z,-1)):
                for b,cb in ((y,1),(w,-1)): f[(a,b)]=f[(b,a)]=ca*cb
            for a,ca in f.items():
                for b,cb in f.items(): Q[(a,b)]=Q.get((a,b),0)+ca*cb
        for (a,b),c in Q.items(): acc({a:1},{b:1},k,wt*q*c/(N*(N-1)*(N-2)*(N-3)))
    want={t:Fr(-eps) for t in itertools.permutations(range(1,nv+1),5)}; want[()]=Fr(nv*(nv-1)*(nv-2)*(nv-3)*(nv-4),nv**5)
    finish(all(tot.get(w,0)==want.get(w,0) for w in set(tot)|set(want)),'%d words compared exactly'%len(set(tot)|set(want)))
def numeric():
    import numpy as np
    rng=np.random.default_rng(7); H=lambda X:X.conj().T; worst=0; mn=1e9
    for nv,d in ((6,3),(6,5),(7,4),(8,3),(10,2)):
        A=[(lambda L:L@H(L))(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))) for _ in range(nv)]; t=np.linalg.eigvalsh(sum(A))[-1]*1.2; A=[None]+[a/t for a in A]; I=np.eye(d); A[0]=I-sum(A[1:])
        F={():I}                                      # subset recursion for S_5
        for l in range(1,6): F={c:sum(F[tuple(x for x in c if x!=i)]@A[i] for i in c) for c in itertools.combinations(range(1,nv+1),l)}
        S=sum(F.values()); c=nv*(nv-1)*(nv-2)*(nv-3)*(nv-4)/nv**5; R=0
        G={b:np.array([[float(P(e).subs(n,nv)) for e in r] for r in x['gram']]) for b,x in DOC.items()}
        for k in range(nv+1):
            nm='A1' if k else 'A0'; w=1/nv if k else 1; O=[i for i in range(1,nv+1) if i!=k]; N=len(O); T=sum(A[i] for i in O)
            tr={'':I,'a':T,'1a':A[k]@T,'a1':T@A[k],'ab':T@T-sum(A[i]@A[i] for i in O)}; E=np.array([tr[t] for t in DOC[nm+'_triv']['types']])
            mn=min(mn,*(np.linalg.eigvalsh(G[b])[0]/np.abs(G[b]).max() for b in G))
            f=lambda E,g:np.einsum('ij,iba,bc,jcd->ad',g,E.conj(),A[k],E,optimize=True)
            R=R+w*f(E,G[nm+'_triv'])
            V=np.array([[{'x':A[x],'1x':A[k]@A[x],'x1':A[x]@A[k],'xy':A[x]@(T-A[x]),'yx':(T-A[x])@A[x]}[t] for t in DOC[nm+'_std']['types']] for x in O]); V=V-V.mean(0)
            for v in V: R=R+w/(N-1)*f(v,G[nm+'_std'])
            q=G[nm+'_sym2'][0,0]/(N*(N-1)*(N-2)*(N-3))
            for x,y,z,u in itertools.permutations(O,4):
                a,b=A[x]-A[z],A[y]-A[u]; e=a@b+b@a; R=R+w*q*H(e)@A[k]@e
        worst=max(worst,np.abs(c*I-eps*S-R).max())
    finish(worst<1e-13 and mn>-1e-12,'max|c-eps*S5-SOS|=%.1e, min relative Gram eig %.1e'%(worst,mn))
{'symbolic':symbolic,'psd':psd,'numeric':numeric,'brute':lambda:brute(int(sys.argv[3]))}[job]()
