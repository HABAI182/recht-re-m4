"""third independent check: evaluate both sides of the certificate identity on random complex PSD tuples (with slack A_0), direct sums"""
import sys,itertools,numpy as np
from verify_cert import gram,KEEP,n
rng=np.random.default_rng(0); H=lambda X:X.conj().T
for sg,sign in (('U',1),('L',-1)):
    B,g,G=gram(sg)
    for nv,d in ((4,3),(5,4),(7,3),(9,2)):
        A=[(lambda L:L@H(L))(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))) for _ in range(nv)]
        s=np.linalg.eigvalsh(sum(A))[-1]*1.3; A=[None]+[a/s for a in A]; A[0]=np.eye(d)-sum(A[1:])
        c=nv*(nv-1)*(nv-2)*(nv-3)/nv**4
        S=sum(A[a]@A[b]@A[e]@A[f] for a,b,e,f in itertools.permutations(range(1,nv+1),4))
        R=np.zeros((d,d),complex); mn=9
        for mid in range(nv+1):
            O=[i for i in range(1,nv+1) if i!=mid];N=len(O);nm='A0' if mid==0 else 'A1';w=1 if mid==0 else 1/nv
            T=sum(A[i] for i in O); I=np.eye(d); Q=T@T-sum(A[i]@A[i] for i in O)
            tr={'':I,'a':T,'1a':A[mid]@T,'a1':T@A[mid],'ab':Q}
            st=lambda x:{'x':A[x],'1x':A[mid]@A[x],'x1':A[x]@A[mid],'xy':A[x]@(T-A[x]),'yx':(T-A[x])@A[x]}
            Gm=lambda t:np.array([[float(G[(nm+t,min(i,j),max(i,j))].subs(n,nv)) for j in range(len(KEEP[nm+t]))] for i in range(len(KEEP[nm+t]))])
            def addsq(Gx,E):
                nonlocal_=0
                for i in range(len(E)):
                    for j in range(len(E)): R[:]+=Gx[i,j]*H(E[i])@A[mid]@E[j]
            Gt=Gm('_triv'); mn=min(mn,np.linalg.eigvalsh(Gt)[0]); addsq(w*Gt,[tr[t] for t in KEEP[nm+'_triv']])
            Gs=Gm('_std'); mn=min(mn,np.linalg.eigvalsh(Gs)[0]); V=[[st(x)[t] for t in KEEP[nm+'_std']] for x in O]; M=[sum(v[i] for v in V)/N for i in range(len(V[0]))]
            for v in V: addsq(w*Gs/(N-1),[a-b for a,b in zip(v,M)])
            if N>=4:
                q=float(G[(nm+'_sym2',0,0)].subs(n,nv)); P=list(itertools.permutations(O,4))
                for x,y,z,u in P:
                    a,b=A[x]-A[z],A[y]-A[u]; e=a@b+b@a; R+=w*q/len(P)*H(e)@A[mid]@e
        print(sg,'n=%d d=%d'%(nv,d),'|c-eps*S4-SOS|=%.1e'%np.abs(c*np.eye(d)-sign*S-R).max(),'min Gram eig %.1e'%mn,flush=True)
