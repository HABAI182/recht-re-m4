"""EXACT verification of the all-n certificate for  c_n I -+ S_4 >= 0  (A_i>=0, sum A_i<=I, n>=4)."""
import json, pickle, sys, time, itertools, random
from fractions import Fraction as Fr
import sympy as sp
from param import n, system, KEEP
s_=sp.symbols('s',nonnegative=True)
def poly_pos(expr):
    """certify expr(n)>0 for all real n>=4. returns method or None"""
    num,den=sp.fraction(sp.cancel(sp.together(expr)))
    res=[]
    for q in (num,den):
        P=sp.Poly(sp.expand(q.subs(n,s_+4)),s_)
        co=P.all_coeffs()
        if all(a>=0 for a in co) and co[-1]>0: res.append((1,'coef'))
        elif all(a<=0 for a in co) and co[-1]<0: res.append((-1,'coef'))
        else:
            if P.eval(0)==0 or P.count_roots(0,None)!=0: return None
            res.append((1 if P.eval(0)>0 else -1,'Sturm'))
    return '/'.join(r[1] for r in res) if res[0][0]*res[1][0]>0 else None
def gram(sg, path=None):
    free,blocks,(B,g,sol)=pickle.load(open('workspace/setup_%s.pkl'%sg,'rb'))
    c={}
    for a,e,v in json.load(open(path or 'workspace/cert_%s.json'%sg)): c[a]=c.get(a,0)+sp.Rational(v)*n**e
    val={f:c.get(f.name,sp.Integer(0)) for f in free}
    A11=c.get('A0t_11',0); 
    for f in free:
        if f.name=='A1t_44': val[f]=sp.expand(n*A11+c.get('W',0)/n)
    G={}
    for key,sym in g.items(): G[key]=sp.factor(sp.cancel(sol.get(sym,sym).subs(val)))
    return B,g,G
def words(U,N_letters,k):
    """explicit list of vectors (dict word->coef) for multiplicity type"""
    pass
def explicit_check(G,sign,nv):
    """brute-force expansion in the free algebra on A_1..A_n with exact Fractions, independent of orbit code"""
    Gv={k:Fr(int(sp.numer(q)),int(sp.denom(q))) for k,v in G.items() for q in [sp.Rational(v.subs(n,nv)) if not (nv==4 and k[0]=='A1_sym2') else sp.Integer(0)]}
    tot={}
    def acc(u,v,mid,c):   # c * u^* A_mid v
        for a,ca in u.items():
            ar=a[::-1]
            for b,cb in v.items():
                t=c*ca*cb
                if mid==0:
                    w=ar+b; tot[w]=tot.get(w,0)+t
                    for i in range(1,nv+1): w=ar+(i,)+b; tot[w]=tot.get(w,0)-t
                else: w=ar+(mid,)+b; tot[w]=tot.get(w,0)+t
    for mid in range(nv+1):
        k=mid; O=[i for i in range(1,nv+1) if i!=k]; N=len(O)
        weight=Fr(1) if mid==0 else Fr(1,nv)
        nm='A0' if mid==0 else 'A1'
        def inst(T,x=None):
            d={}
            if x is None:
                L=sorted(set(T)-{'1'})
                for t in itertools.permutations(O,len(L)):
                    m=dict(zip(L,t)); m['1']=k; d[tuple(m[c] for c in T)]=1
            else:
                ys=[y for y in O if y!=x] if 'y' in T else [None]
                for y in ys: d[tuple({'x':x,'y':y,'1':k}[c] for c in T)]=1
            return d
        tr=KEEP[nm+'_triv']; E=[inst(T) for T in tr]
        for i in range(len(tr)):
            for j in range(len(tr)): acc(E[i],E[j],mid,weight*Gv[(nm+'_triv',min(i,j),max(i,j))])
        ts=KEEP[nm+'_std']
        W=[]
        for T in ts:
            vs=[inst(T,x) for x in O]; mean={}
            for v in vs:
                for w,c in v.items(): mean[w]=mean.get(w,0)+Fr(c,N)
            W.append([{w:v.get(w,0)-mean[w] for w in mean} for v in vs])
        for i in range(len(ts)):
            for j in range(len(ts)):
                for x in range(N): acc(W[i][x],W[j][x],mid,weight*Fr(1,N-1)*Gv[(nm+'_std',min(i,j),max(i,j))])
        if N>=4:
            q=Gv[(nm+'_sym2',0,0)]; quads=list(itertools.permutations(O,4)); wt=weight*q/len(quads)
            for x,y,z,w in quads:
                v={}
                for p,a in ((x,1),(z,-1)):
                    for r,b in ((y,1),(w,-1)): v[(p,r)]=a*b; v[(r,p)]=a*b
                acc(v,v,mid,wt)
    c=Fr(nv*(nv-1)*(nv-2)*(nv-3),nv**4); tgt={():c}
    for t in itertools.permutations(range(1,nv+1),4): tgt[t]=Fr(-sign)
    return all(tot.get(w,0)==tgt.get(w,0) for w in set(tot)|set(tgt))
if __name__=='__main__':
    allok=True; out={}
    # usage: verify_cert.py U|L [cert.json]   (run both signs as separate parallel processes)
    want=sys.argv[1] if len(sys.argv)>1 else 'UL'; path=sys.argv[2] if len(sys.argv)>2 else None
    for sg,sign in (('U',1),('L',-1)):
        if sg not in want: continue
        B,g,G=gram(sg,path)
        _,g2,E=system(sign)
        sub={g2[k]:G[k] for k in G}
        ok=all(sp.cancel(sp.together(e.subs(sub) if hasattr(e,'subs') else e))==0 for e in E.values())
        print(sg,'symbolic-n linear identities (%d patterns):'%len(E),ok,flush=True); allok&=ok
        for name,T,M in B:
            k=len(T); X=sp.Matrix(k,k,lambda i,j:G[(name,min(i,j),max(i,j))]); idx=list(range(k)); ker=None
            if name=='A1_std': ker=sp.Matrix([0,1,-1,1,-1]); idx=[0,1,2,3]
            if name=='A1_triv' and sg=='U': ker=sp.Matrix([1,(n-1)/n,(n-1)/n**2,(n-1)/n**2,(n-1)*(n-2)/n**2]); idx=[1,2,3,4]
            if ker is not None:
                z=(X*ker).applyfunc(sp.cancel)==sp.zeros(k,1); allok&=z; print('  ',name,'kernel exact:',z)
            Y=X.extract(idx,idx)
            if name=='A1_sym2':
                r=poly_pos(sp.cancel(Y[0]/(n-4))); print('  ',name,'= (n-4)*positive:',r); allok&=r is not None
            else:
                r=[poly_pos(Y[:m,:m].det(method='berkowitz')) for m in range(1,len(idx)+1)]; print('  ',name,'leading minors >0 for all n>=4:',r,flush=True); allok&=all(r)
            out[sg+':'+name]={'types':T,'gram':[[str(X[i,j]) for j in range(k)] for i in range(k)]}
        for nv in (4,5,6):
            t=time.time(); r=explicit_check(G,sign,nv); allok&=r; print('   brute-force free-algebra identity n=%d:'%nv,r,'%.1fs'%(time.time()-t),flush=True)
    json.dump(out,open('workspace/certificate_exact_%s.json'%want,'w'),indent=1)
    print(want,'ALL EXACT CHECKS PASSED' if allok else 'FAILURE'); sys.exit(0 if allok else 1)
