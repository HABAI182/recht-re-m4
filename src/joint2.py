from joint import *
# per-n centres in new coords, then joint with D from centres for various upper grids
for sign in (1,-1):
    free,blocks,ex,nums=load(sign)
    X={nv:center(nums[nv],len(free))[1] for nv in GRID if nv<=300}
    print([f.name for f in free])
    for nv in X: print(nv,np.array2string(X[nv],precision=3,suppress_small=True) if X[nv] is not None else None,flush=True)
    for top in (12,32,120,1000,10000):
        sub={k:v for k,v in nums.items() if k<=top}
        c=fit(free,nums,ANS[sign]); D=diagD(sub,ANS[sign],free,c)
        for k in D:
            if X.get(k) is not None: D[k]=[np.diag(C0+np.tensordot(X[k],Cs,1)) for _,C0,Cs in sub[k]]
        t,names,c,st=joint(sub,ANS[sign],free,D); print(sign,top,'t=%.5f'%t,st,flush=True)
        print({k:round(float(v),3) for k,v in zip(names,c)},flush=True)
