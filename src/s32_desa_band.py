"""Exact table for the one-orbit unital family A_j = sqrt(I + u z_j^T + z_j u^T) (gamma = 1) in dimension n: E_wr = I and
<u,E_wo u> = N_k with alpha,beta in Q(sqrt 2). Lists, for each k, all n >= k with N_k(n) > 1. Numbers a+b sqrt2 are integer pairs over a common scale.
Recursion checked against explicit matrices in Q(sqrt 2). usage: kmax"""
import sys, itertools
from fractions import Fraction as Q
class S:                                   # a + b sqrt 2
    __slots__=("a","b")
    def __init__(s,a,b=0): s.a,s.b=Q(a),Q(b)
    def __add__(s,o): return S(s.a+o.a,s.b+o.b)
    def __sub__(s,o): return S(s.a-o.a,s.b-o.b)
    def __mul__(s,o): return S(s.a*o.a+2*s.b*o.b,s.a*o.b+s.b*o.a)
    def pos(s):                            # sign > 0, exact
        a,b=s.a,s.b
        if a>=0 and b>=0: return a>0 or b>0
        if a<=0 and b<=0: return False
        return a*a>2*b*b if a>0 else 2*b*b>a*a
    def __eq__(s,o): return s.a==o.a and s.b==o.b
    def f(s): return float(s.a)+float(s.b)*2**.5
def Ns(n,kmax):
    r=S(Q(-1,n-1)); h=S(0,Q(1,2)); al,C,N=S(1),S(0),S(1); out=[]
    for _ in range(kmax):
        be=r*C; N=N+S(2)*al*be; t=h*(al+be); C=C+t-be; al=t; out.append(N)
    return out
def dense(n,k):
    """entries scaled so that only sqrt2 occurs: basis u, and R^n vectors p_j = e_j - 1/n with <p_i,p_j> = d_ij - 1/n; z_j = c p_j, c^2 = n/(n-1).
    A_j x for x = s u + sum y_i c p_i : A = I + (sqrt2 - 1) q q^T - q' q'^T with q=(u+z)/sqrt2, q'=(u-z)/sqrt2 ; A = I - uu^T - zz^T + (uu^T+zz^T+uz^T+zu^T)/sqrt2"""
    g=lambda i,j: Q(1) if i==j else Q(-1,n-1); h=S(0,Q(1,2)); tot=S(0); cnt=0
    for w in itertools.permutations(range(n),k):
        s=S(1); y=[S(0)]*n
        for j in w:
            zx=S(0)
            for i in range(n): zx=zx+y[i]*S(g(i,j))
            t=h*(s+zx); y[j]=y[j]-zx+t; s=t
        v=s*s
        for i in range(n):
            for j in range(n): v=v+y[i]*y[j]*S(g(i,j))
        tot=tot+v; cnt+=1
    return tot*S(Q(1,cnt))
for n,k in ((3,2),(3,3),(4,3),(4,4),(5,4),(5,5)): assert dense(n,k)==Ns(n,k)[-1]; 
print("recursion = explicit matrices in Q(sqrt2) at (n,k) = (3,2),(3,3),(4,3),(4,4),(5,4),(5,5)",flush=True)
km=int(sys.argv[1]); good={k:[] for k in range(2,km+1)}; n=2; val={}
while n<=km*km//8+km+4:
    L=Ns(n,min(km,n)) if n>2 else Ns(2,2) if False else Ns(n,min(km,n))
    for k in range(2,min(km,n)+1):
        if L[k-1].pos() and (L[k-1]-S(1)).pos():
            good[k].append(n)
            if n==k: val[k]=L[k-1].f()
    n+=1
print("k: [n_min..n_max] with N_k(n)>1 (contiguous?), value at n=k")
for k in good:
    g=good[k]; print(k,(g[0],g[-1],g==list(range(g[0],g[-1]+1)),round(val.get(k,0),4),"n_max/k^2=%.3f"%(g[-1]/k**2)) if g else "none")
