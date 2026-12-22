"""NC-SOS driver for m=4 (and m=5 calibration): S_n-reduced exact SDP values, full basis and minimal 16-word basis.
Pipeline: orbit_sdp.py (SDP) -> param2/center.py (exact affine parametrisation) -> roundcert.py (rational rounding)
          -> verify_cert.py (exact all-n verification) -> verify_numeric.py (random-matrix check)."""
import time
from orbit_sdp import *
from param import KEEP
if __name__=='__main__':
    t0=time.time()
    print(' m    n   basis     c_n          U-optimum/c_n   L-optimum/c_n')
    for m in (4,5):
        for nv in ((4,5,6,7,8,9,10,11,12,13,16,24,40,100,1000) if m==4 else (5,6,7,8)):
            c=float(ff(nv,m))/nv**m
            for nm,keep in (('full',None),('min16',KEEP)):
                if m==5 and nm=='min16': continue
                bl=build_blocks(nv,'01',keep); r=[]
                for sg in (1,-1):
                    p,d,st,_,_=solve(nv,m,sg,blocks=bl,tol=1e-9); r.append('%.7f(%s)'%(p/c,st))
                print('%2d %5d  %-6s %.9f  %s'%(m,nv,nm,c,'  '.join(r)),flush=True)
    print('done %.1fs'%(time.time()-t0))
