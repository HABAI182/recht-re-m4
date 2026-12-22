"""greedy elimination of multiplier types while the certificate still proves the bound for all test n"""
import sys, time, math
from orbit_sdp import *
t0=time.time()
def ok(keep, sg, ns):
    for n in ns:
        c=float(ff(n,4))/n**4
        try: p,d,st,_,_=solve(n,4,sg,blocks=restrict(BL[n],keep),tol=1e-9)
        except BaseException as e: return False
        if not (st in('Solved','AlmostSolved') and max(p,d)<=c*(1+3e-6)): return False
    return True
ns=(4,5,6,7,9,13,30,100)
BL={n:build_blocks(n) for n in ns}
import random
for sg in (1,-1):
    for trial in range(12):
        random.seed(trial)
        keep={name:list(T) for name,T,M in BL[9]}
        items=[(k,t) for k in keep for t in keep[k]]
        random.shuffle(items)
        items.sort(key=lambda kt: -len(kt[1]) if trial%2 else 0)
        for k,t in items:
            if time.time()-t0>85: break
            k2={a:[x for x in b if not(a==k and x==t)] for a,b in keep.items()}
            if ok(k2,sg,ns): keep=k2
        else:
            print('U' if sg>0 else 'L',trial,sum(map(len,keep.values())),{a:b for a,b in keep.items() if b},'%.0fs'%(time.time()-t0),flush=True)
        if time.time()-t0>(42 if sg>0 else 85): break
