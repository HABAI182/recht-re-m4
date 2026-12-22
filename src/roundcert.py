"""greedy rational rounding of the n-parametric certificate; writes workspace/cert_{U,L}.json"""
import sys, json, time
from fractions import Fraction
from joint import *
import joint as J
sign=1 if sys.argv[1]=='U' else -1; T0=time.time(); OUT=sys.argv[4] if len(sys.argv)>4 else 'workspace/cert_%s.json'%sys.argv[1]; ZT=float(sys.argv[2]) if len(sys.argv)>2 else .25; RT=float(sys.argv[3]) if len(sys.argv)>3 else .25
J.GRID[:]=[4,4.1,4.25,4.5,4.75,5,5.3,5.6,6,6.5,7,7.5,8,9,10,11,12,13,14,17,20,25,32,45,70,120,300,1000,10000,10**5]
free,blocks,ex,nums=load(sign); ans=ANS[sign]
c=fit(free,nums,ans); D=diagD(nums,ans,free,c)
for k in D:
    if k<=120: x=center(nums[k],len(free))[1]; D[k]=[np.diag(C0+np.tensordot(x,Cs,1)) for _,C0,Cs in nums[k]]
t,names,c,st=J.joint(nums,ans,free,D); print('t0',t,st,flush=True)
D=diagD(nums,ans,free,c); t,names,c,st=J.joint(nums,ans,free,D); print('t1',t,st,'%.1fs'%(time.time()-T0),flush=True)
D=diagD(nums,ans,free,c); t0,names,c,st=J.joint(nums,ans,free,D); print('t2',t0,st,'%.1fs'%(time.time()-T0),flush=True)
fix={}
def ev(fx):
    t,_,c,st=J.joint(nums,ans,free,D,fx); return (t if st in('Solved','AlmostSolved') else -1),c
# 1) drop low-order terms
for nm in sorted(names,key=lambda x:x[1]):
    if nm[1]>=0 or time.time()-T0>80: continue
    fx=dict(fix);fx[nm]=Fraction(0); tt,cc=ev(fx)
    if tt>ZT*t0: fix=fx;c=cc;print('zero',nm,tt,flush=True)
# 2) round, leading (stiffest) first
order=sorted([x for x in names if x not in fix],key=lambda x:-x[1])
thr=RT*t0
for i,nm in enumerate(order):
    tau=thr*(1-0.6*(i+1)/len(order)); done=False
    for den in (1,2,4,8,16,32,64,128,256,512):
        v=c[names.index(nm)]; b=round(v*den)
        best=None
        for q in (b,b-1,b+1):
            fx=dict(fix);fx[nm]=Fraction(q,den); tt,cc=ev(fx)
            if tt>tau and (best is None or tt>best[0]): best=(tt,fx,cc)
            if best: break
        if best: fix,c=best[1],best[2];print(nm,fix[nm],'t=%.5f'%best[0],'%.1fs'%(time.time()-T0),flush=True);done=True;break
    if not done or time.time()-T0>86: print('FAILED/timeout at',nm);sys.exit(1)
json.dump([[a,e,str(fix[(a,e)])] for a,e in names if fix[(a,e)]!=0],open(OUT,'w'))
print('OK',open(OUT).read())
