"""Theorem B: for every k >= 7 and k <= n <= 2k-7 the second Recht-Re inequality fails in dimension n (family of s32_desa_band.py).
With rho = 1/(n-1), s = 1/sqrt2, v = (alpha, C), v_0 = (1,0): alpha' = s(alpha - rho C), C' = C + alpha' + rho C, N' = N - 2 rho alpha C.
(1) identity: N_k - 1 = rho/D (q(v_0) - q(v_k)), q = (rho+r2+3)a^2 + 2(rho+1) a C + (r2+1-rho) C^2, D = (r2-1-rho)(rho+r2+2), r2 = sqrt2   [exact, polynomial]
(2) n = 7..101, ceil((n+7)/2) <= k <= n: N_k > 1  [exact in Q(sqrt2)]
(3) n >= 102: the estimate in the report; the numerical constants are checked here with integer square roots."""
import sys; sys.argv=[sys.argv[0],"2"]
from fractions import Fraction as Q
from math import isqrt
import sympy as sp
r2=sp.sqrt(2); r,a,C=sp.symbols("rho a C"); s=r2/2
q=lambda a,C:(r+r2+3)*a**2+2*(r+1)*a*C+(r2+1-r)*C**2
a1=s*(a-r*C); C1=C+a1+r*C; D=(r2-1-r)*(r+r2+2)
assert sp.expand((-2*r*a*C)*D-r*(q(a,C)-q(a1,C1)))==0; print("(1) identity OK")
tr=1+s+r*(1-s); det=s*(1+r); M=sp.Matrix([[s,-s*r],[s,1+r-s*r]]); assert sp.expand(M.trace()-tr)==0 and sp.expand(M.det()-det)==0
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()): import s32_desa_band as B
cnt=0; margin=9
for n in range(7,102):
    L=B.Ns(n,n)
    for k in range((n+8)//2,n+1): x=L[k-1]-B.S(1); assert x.pos(),(n,k); cnt+=1

print("(2) exact: N_k > 1 for all",cnt,"pairs with 7 <= n <= 101, (n+7)/2 <= k <= n")
# (3) rho <= 1/101: disc(rho) = tr^2-4det decreasing on [0,1/101], lam+ <= 1 - r2 rho, need (r2+1)/(2 disc) * exp(-r2) < r2+3
R=10**30; lo=Q(isqrt(2*R*R),R); hi=lo+Q(1,R); x=Q(1,101)
disc=sp.expand(tr**2-4*det); d0=sp.expand(disc.coeff(r,0)); d1=sp.expand(disc.coeff(r,1)); d2=sp.expand(disc.coeff(r,2)); print("disc =",d0,"+ (",d1,") rho + (",d2,") rho^2")
assert sp.simplify(d0-(sp.Rational(3,2)-r2))==0 and sp.simplify(d1-(1-2*r2))==0 and sp.simplify(d2-(sp.Rational(3,2)-r2))==0
dmin=(Q(3,2)-hi)+(1-2*hi)*x                                   # lower bound of disc on [0,1/101] (rho^2 term dropped)
e=sum(Q(1,f) for f in (1,)); t=1; e=Q(1); 
for j in range(1,20): t=t*lo/j; e+=t                          # e <= exp(sqrt2)
lhs=(hi+1)/(2*dmin)/e; rhs=lo+3; print("(3)",float(lhs),"<",float(rhs)); assert dmin>0 and lhs<rhs
lam=lambda rr:float((tr+sp.sqrt(disc)).subs(r,rr)/2); assert sp.expand((1-r2*r)**2-tr*(1-r2*r)+det).coeff(r,0)==0 and sp.simplify(sp.expand((1-r2*r)**2-tr*(1-r2*r)+det).coeff(r,1))==0
print("    char.poly at 1-r2 rho =",sp.factor(sp.expand((1-r2*r)**2-tr*(1-r2*r)+det)))
# lam-/lam+ <= 3/4 on [0,1/101], and (3/4)^((n+5)/2) <= 2/(n-1) for n >= 102 (true at 102; the left side falls faster)
sd=Q(isqrt(int(dmin*R*R)),R); lp=(1+lo/2+sd)/2; lm=(hi/2)*(1+x)/lp; print("    lam+ >=",float(lp),"lam- <=",float(lm)); assert lm/lp<Q(3,4) and lp>Q(49,50) and Q(3,4)**53<Q(2,101)
print("ALL PASS")
