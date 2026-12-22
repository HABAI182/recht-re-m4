from verify_cert import *
B,g,G=gram('L')
X=sp.Matrix(5,5,lambda i,j:G[('A1_triv',min(i,j),max(i,j))])
for m in (4,5):
    q=sp.fraction(sp.cancel(X[:m,:m].det(method='berkowitz')))[0]
    print(m,[sp.N(r,8) for r in sp.Poly(q,n).real_roots() if r>3.5], [ (k,float(q.subs(n,k))>0) for k in (4,5,6,7,8,9,10,11,13,50,1000)])
