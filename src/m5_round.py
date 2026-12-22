"""joint-in-n Laurent ansatz + greedy rational rounding (m=5, all n>=6). usage: m5_round.py U|L ZT RT OUT [min_exp]"""
import sys,json,time,pickle
from fractions import Fraction
import joint as J
from joint import np,sp,basis_eval,diagD,fast,reparam,center
sg,ZT,RT,OUT=sys.argv[1],float(sys.argv[2]),float(sys.argv[3]),sys.argv[4]; ME=int(sys.argv[5]) if len(sys.argv)>5 else -2
sign=1 if sg=='U' else -1; T0=time.time()
def reparam5(free,blocks,sign):
    # A1t_44 = n*A0t_11 - sign*n(n-3)(n-4)/((n-1)(n-2)) + W/n
    nm=[f.name for f in free]; b=nm.index('A1t_44'); n=J.n; sh=-sign*n*(n-3)*(n-4)/((n-1)*(n-2))
    fr,nb=reparam(free,blocks); out=[]
    for (name,C0,Cs),(_,_,old) in zip(nb,blocks): out.append((name,(C0+sh*old[b]).applyfunc(sp.factor),Cs))
    return fr,out
GRID=[6,6.1,6.25,6.5,6.75,7,7.3,7.6,8,8.5,9,9.5,10,11,12,13,14,17,20,25,32,45,70,120,300,1000,10000,10**5]
free,blocks,ex=pickle.load(open('workspace/m5_setup_%s.pkl'%sg,'rb')); free,blocks=reparam5(free,blocks,sign)
f=fast(blocks); nums={nv:f(nv) for nv in GRID}
ans={k:[e for e in v if e>=ME] for k,v in J.ANS[sign].items()}
pts=[6,7,8,9,10,12,14,17,20,25,32]; X={nv:center(nums[nv],len(free))[1] for nv in pts}
A=[];y=[]
for nv in pts:
    P=basis_eval(ans,free,nv)
    for a in range(len(free)): w=1/(abs(X[nv][a])+.3); A.append(P[a]*w); y.append(X[nv][a]*w)
c=np.linalg.lstsq(np.array(A),np.array(y),rcond=None)[0]; D=diagD(nums,ans,free,c)
for k in pts: D[k]=[np.diag(C0+np.tensordot(X[k],Cs,1)) for _,C0,Cs in nums[k]]
for it in range(4):
    t0,names,c,st=J.joint(nums,ans,free,D); print(sg,'it',it,'t=%.5f'%t0,st,'%.1fs'%(time.time()-T0),flush=True)
    if it<3: D=diagD(nums,ans,free,c)
if t0>0: print({k:round(float(v),3) for k,v in zip(names,c)},flush=True)
if t0<1e-4: sys.exit('infeasible ansatz')
fix={}
def ev(fx):
    t,_,c,st=J.joint(nums,ans,free,D,fx); return (t if st in('Solved','AlmostSolved') else -1),c
for nm in sorted(names,key=lambda x:x[1]):
    if nm[1]>=0 or time.time()-T0>50: continue
    fx=dict(fix);fx[nm]=Fraction(0); tt,cc=ev(fx)
    if tt>ZT*t0: fix=fx;c=cc;print('zero',nm,'%.5f'%tt,flush=True)
order=sorted([x for x in names if x not in fix],key=lambda x:-x[1]); thr=RT*t0
for i,nm in enumerate(order):
    tau=thr*(1-0.6*(i+1)/len(order)); best=None
    for den in (1,2,4,8,16,32,64,128,256,512):
        b=round(c[names.index(nm)]*den)
        for q in (b,b-1,b+1):
            fx=dict(fix);fx[nm]=Fraction(q,den); tt,cc=ev(fx)
            if tt>tau: best=(tt,fx,cc);break
        if best: break
    if not best or time.time()-T0>85: sys.exit('FAILED/timeout at %s'%(nm,))
    fix,c=best[1],best[2]; print(nm,fix[nm],'t=%.5f'%best[0],flush=True)
json.dump([[a,e,str(fix[(a,e)])] for a,e in names if fix[(a,e)]!=0],open(OUT,'w')); print('OK %.1fs'%(time.time()-T0),open(OUT).read())
