"""m=5 landscape: S_n-reduced degree-5 NC-SOS SDP (all multipliers g^* A_k g, deg g<=2, k=0..n), both signs."""
import json, time
from fractions import Fraction
from orbit_sdp import *
T0=time.time(); rows=[]
for n in (5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,25,50,100,1000):
    c=float(Fraction(ff(n,5),n**5)); r={'n':n,'c':c}
    for sg,nm in ((1,'plus'),(-1,'minus')):
        p,d,st,_,_=solve(n,5,sg); r['R_'+nm+'_primal']=p/c; r['R_'+nm+'_dual']=d/c; r['status_'+nm]=st
    rows.append(r)
    print('n=%4d c=%.9f  R+ in [%.8f,%.8f] %s  R- in [%.8f,%.8f] %s'%(n,c,r['R_plus_primal'],r['R_plus_dual'],r['status_plus'],r['R_minus_primal'],r['R_minus_dual'],r['status_minus']),flush=True)
    if time.time()-T0>85: print('budget');break
json.dump(rows,open('workspace/m5_landscape.json','w'),indent=1); print('%.1fs'%(time.time()-T0))
