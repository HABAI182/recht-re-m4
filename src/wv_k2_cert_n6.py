# n=6: same system, D-scaling varied; candidates judged only by the exact test in wv_k2_cert
import sys; sys.path.insert(0, r'D:\AutoMath\recht_re4\src'); e=float(sys.argv[1]); w=float(sys.argv[2]); sys.argv=['x','6','60']
import cert_lib; from ncsos_lib import K; o=cert_lib.center
def c(blk,tgt,n,**k):
    k['D']=[[float(n)**(-e*len(set(b[0])-{K})-w*len(b[0])) for b in B] for _,_,B,_ in blk]; k['tmax']=1.0; return o(blk,tgt,n,**k)
cert_lib.center=c; src=open(r'D:\AutoMath\recht_re4\src\wv_k2_cert.py').read(); exec(compile(src,'wv','exec'))
