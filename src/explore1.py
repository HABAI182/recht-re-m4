from orbit_sdp import *
A='all'
d1={'A0_triv':['','a'],'A0_std':['x'],'A1_triv':['','1','a'],'A1_std':['x']}
opts={
 'full5':(  '01',None),
 'S2+deg1':('S01',dict(d1,AS_triv=A,AS_std=A,AS_sym2=A,AS_alt2=A)),
 'S2hom+deg1':('S01',dict(d1,AS_triv=['aa','ab'],AS_std=['xx','xy','yx'],AS_sym2=A,AS_alt2=A)),
 'S2,noA1':('S01',dict(AS_triv=A,AS_std=A,AS_sym2=A,AS_alt2=A,A0_triv=['','a'],A0_std=['x'])),
 'A1 homog2':('01',dict(A1_triv=['11','1a','a1','aa','ab'],A1_std=['1x','x1','xx','xy','yx'],A1_sym2=A,A1_alt2=A,A0_triv=A,A0_std=A,A0_sym2=A,A0_alt2=A)),
}
for nm,(mids,keep) in opts.items():
    for n in (4,5,6,8,20,100):
        c=float(ff(n,4))/n**4; bl=build_blocks(n,mids,keep); r=[]
        for sg in (1,-1):
            try:
                p,d,st,_,_=solve(n,4,sg,blocks=bl,tol=1e-9); r.append('%s ratio %.7f %s'%('LU'[sg>0],d/c,st))
            except BaseException as e: r.append(repr(e)[:80])
        print(nm,n,r,flush=True)
