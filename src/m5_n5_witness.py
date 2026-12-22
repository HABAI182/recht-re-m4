"""exact witness that m=n=5 fails: five rank-one 2x2 matrices v v^* with small Gaussian-integer v. Search in float, certify in Fractions."""
import itertools,json,time,numpy as np
from fractions import Fraction as Fr
from scipy.optimize import minimize
T0=time.time(); rng=np.random.default_rng(3); PM=np.array(list(itertools.permutations(range(5)))); c=120/5**5
def R(V):    # V (...,5,2)
    A=np.einsum('...ia,...ib->...iab',V,V.conj()); W=A[...,PM[:,0],:,:]
    for j in range(1,5): W=W@A[...,PM[:,j],:,:]
    return -np.linalg.eigvalsh(W.sum(-3))[...,0]/(c*np.linalg.eigvalsh(A.sum(-3))[...,-1]**5)
f=lambda x:-R((x[:10]+1j*x[10:]).reshape(5,2)); best=[]
while time.time()-T0<15:
    r=minimize(f,rng.normal(size=20),method='BFGS',options={'maxiter':300}); best.append((-r.fun,r.x))
best.sort(key=lambda t:-t[0]); print('best float',best[0][0],flush=True); found=None
for K in range(2,40):
    if found or time.time()-T0>50: break
    for v,x in best[:12]:
        V=(x[:10]+1j*x[10:]).reshape(5,2)
        Q=np.linalg.qr(rng.normal(size=(400,2,2))+1j*rng.normal(size=(400,2,2)))[0]; Z=np.einsum('ia,qab->qib',V,Q)*np.exp(2j*np.pi*rng.random((400,5,1))); Z=Z/np.abs(Z).max((1,2),keepdims=True)*K
        Z=np.round(Z.real)+1j*np.round(Z.imag); r=R(Z); i=int(r.argmax())
        if r[i]>1.002: found=(K,Z[i],r[i]); break
K,Z,r=found; vec=[[(int(z.real),int(z.imag)) for z in row] for row in Z]; print('K',K,'ratio',r,vec)
class C(tuple): pass
mul=lambda a,b:(a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]); add=lambda a,b:(a[0]+b[0],a[1]+b[1]); cj=lambda a:(a[0],-a[1])
mm=lambda X,Y:[[add(mul(X[i][0],Y[0][j]),mul(X[i][1],Y[1][j])) for j in (0,1)] for i in (0,1)]; ma=lambda X,Y:[[add(X[i][j],Y[i][j]) for j in (0,1)] for i in (0,1)]
A=[[[mul(v[i],cj(v[j])) for j in (0,1)] for i in (0,1)] for v in vec]; O=[[(0,0)]*2]*2; S=O; Pm=O
for a in A: Pm=ma(Pm,a)
for p in itertools.permutations(range(5)):
    W=A[p[0]]
    for q in p[1:]: W=mm(W,A[q])
    S=ma(S,W)
assert all(X[0][0][1]==0==X[1][1][1] and X[0][1]==cj(X[1][0]) for X in (S,Pm))
det=lambda X,t:(X[0][0][0]-t)*(X[1][1][0]-t)-(X[0][1][0]**2+X[0][1][1]**2)   # det(X-t)
lam=max(np.linalg.eigvalsh(np.array([[complex(*z) for z in r] for r in Pm]))); t=Fr(int(np.ceil(lam*1000)),1000)
okP=det(Pm,t)>=0 and t>=Fr(Pm[0][0][0]+Pm[1][1][0],2)       # P<=t I
b=Fr(120,3125)*t**5; okS=det(S,-b)<0                          # S + b I has a negative eigenvalue => -lambda_min(S)>c t^5
print('P=',Pm,'S5=',S,'t=',t,'exact: P<=tI',okP,' S5+c t^5 I not PSD',okS)
json.dump({'vectors_gaussian_integers_[re,im]':vec,'P':Pm,'S5':S,'t':str(t),'P_le_tI':okP,'violates_L5':okS,'ratio_float':float(r)},open('workspace/m5_n5_exact_witness.json','w'))
assert okP and okS; print('EXACT n=5 COUNTEREXAMPLE CERTIFIED')
