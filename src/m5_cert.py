"""m=5: free coefficients -> full exact Gram matrices (rational in n); orbit identity (symbolic n) + minors + LDL^T pivots for all real n>=6.
usage: m5_cert.py U|L cert.json [out.json]"""
import json,pickle,sys,time
from m5_param import *
from m5_center import KV,CV
s_=sp.symbols('s',nonnegative=True)
def poly_pos(expr):
    num,den=sp.fraction(sp.cancel(sp.together(expr))); res=[]
    for q in (num,den):
        P=sp.Poly(sp.expand(q.subs(n,s_+6)),s_); co=P.all_coeffs()
        if all(a>=0 for a in co) and co[-1]>0: res.append((1,'coef'))
        elif all(a<=0 for a in co) and co[-1]<0: res.append((-1,'coef'))
        elif P.eval(0)==0 or P.count_roots(0,None)!=0: return None
        else: res.append((1 if P.eval(0)>0 else -1,'Sturm'))
    return '/'.join(r[1] for r in res) if res[0][0]*res[1][0]>0 else None
def gram5(sg,path):
    sign=1 if sg=='U' else -1
    free,blocks,(B,g,sol)=pickle.load(open('workspace/m5_setup_%s.pkl'%sg,'rb')); c={}
    for a,e,v in json.load(open(path)): c[a]=c.get(a,0)+sp.Rational(v)*n**e
    val={f:c.get(f.name,sp.Integer(0)) for f in free}
    for f in free:
        if f.name=='A1t_44': val[f]=n*c.get('A0t_11',0)-sign*n*(n-3)*(n-4)/((n-1)*(n-2))+c.get('W',0)/n
    return B,g,{k:sp.factor(sp.cancel(sp.together(sol.get(y,y).subs(val)))) for k,y in g.items()}
if __name__=='__main__':
    sg,path=sys.argv[1:3]; T0=time.time(); sign=1 if sg=='U' else -1; B,g,G=gram5(sg,path)
    _,g2,E=system5(sign); sub={g2[k]:G[k] for k in G}
    ok=all(sp.cancel(sp.together(sp.sympify(e).subs(sub)))==0 for e in E.values()); print(sg,path,'orbit identity, symbolic n, %d patterns:'%len(E),ok)
    out={};ldl={}
    for name,T,M in B:
        k=len(T); X=sp.Matrix(k,k,lambda i,j:G[(name,min(i,j),max(i,j))]); idx=list(range(k)); ker=None
        if name=='A1_std': ker=sp.Matrix(CV); idx=[0,1,2,3]
        if name=='A1_triv' and sg=='U': ker=sp.Matrix(KV); idx=[1,2,3,4]
        if ker is not None: z=(X*ker).applyfunc(sp.cancel)==sp.zeros(k,1); ok&=z; print('  ',name,'kernel exact:',z)
        Y=X.extract(idx,idx); mins=[sp.factor(sp.cancel(sp.together(Y[:m,:m].det(method='berkowitz')))) for m in range(1,len(idx)+1)]
        r=[poly_pos(m) for m in mins]; ok&=all(r); print('  ',name,'leading minors > 0 for all real n>=6:',r,flush=True)
        out[name]={'types':T,'gram':[[str(X[i,j]) for j in range(k)] for i in range(k)],'kernel':None if ker is None else [str(x) for x in ker],'pd_index':idx}
        if all(r): # exact LDL^T of the PD part
            m=len(idx); L=sp.eye(m); D=[]; S=Y.copy()
            for p in range(m):
                D.append(sp.factor(sp.cancel(mins[p]/(mins[p-1] if p else 1))))
                for i in range(p+1,m): L[i,p]=sp.factor(sp.cancel(sp.together(S[i,p]/D[p])))
                for i in range(p+1,m):
                    for j in range(p+1,m): S[i,j]=sp.cancel(sp.together(S[i,j]-L[i,p]*D[p]*L[j,p]))
            chk=all(sp.cancel(sp.together((L*sp.diag(*D)*L.T-Y)[i,j]))==0 for i in range(m) for j in range(i+1)); ok&=chk; print('     LDL^T exact:',chk)
            ldl[name]={'pd_index':idx,'D':[str(d) for d in D],'L':[[str(L[i,j]) for j in range(m)] for i in range(m)],
              'minor_numerators_in_s=n-6':[str(sp.Poly(sp.expand(sp.fraction(q)[0].subs(n,s_+6)),s_).as_expr()) for q in mins],'positivity':r}
    deg=max(sp.degree(sp.fraction(v)[0],n) for v in G.values())
    print(sg,path,'PASS' if ok else 'FAIL','size',sum(len(str(v)) for v in G.values()),'maxdeg',deg,'%.0fs'%(time.time()-T0))
    if ok and len(sys.argv)>3: json.dump({'gram':out,'ldl':ldl},open(sys.argv[3],'w'),indent=1)
    sys.exit(0 if ok else 1)
