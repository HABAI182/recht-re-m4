"""randomised greedy elimination of multiplier words for m=5. usage: m5_greedy.py U|L trial"""
import sys,time,random
from orbit_sdp import *
T0=time.time(); sg=1 if sys.argv[1]=='U' else -1; trial=int(sys.argv[2]); ns=(6,7,9,13,30,200)
BL={n:build_blocks(n) for n in ns}
def ok(keep):
    for n in ns:
        c=float(ff(n,5))/n**5
        try: p,d,st,_,_=solve(n,5,sg,blocks=restrict(BL[n],keep),tol=1e-9)
        except BaseException: return False
        if not (st in('Solved','AlmostSolved') and max(p,d)<=c*(1+3e-6)): return False
    return True
random.seed(trial); keep={a:list(T) for a,T,M in BL[9]}
items=[(k,t) for k in keep for t in keep[k]]; random.shuffle(items)
rep=lambda t: len(set(t))<len(t) or t in('alt2',)
if trial%3: items.sort(key=lambda kt:(not rep(kt[1])))   # repeated-letter words and alt first
if trial%3==2: items.sort(key=lambda kt:(not rep(kt[1]),kt[0][1]=='1'))
done=True
for k,t in items:
    if time.time()-T0>82: done=False;break
    k2={a:[x for x in b if not(a==k and x==t)] for a,b in keep.items()}
    if ok(k2): keep=k2
print(sys.argv[1],trial,'complete' if done else 'TIMEOUT',sum(map(len,keep.values())),{a:b for a,b in keep.items() if b},'%.0fs'%(time.time()-T0),flush=True)
