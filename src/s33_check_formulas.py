"""Numerical check of the normalisation used in AutoMath/UpperBoundFactor3 (floating point)."""
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
import math, itertools, random
import numpy as np

def fam(n, th):
    N = float(n); be = 1 - math.cos(th)
    ks = (1 + be*(N-2))/(N-1); ms = 2*N*(1-be)/((N-1)*(N-3))
    lam = 2*be/(ks+ms)
    k2, m2 = lam*ks, lam*ms
    ka = math.sqrt(k2); ep = math.sqrt(m2*(N-1)*(N-2)/(4*N))
    def g(i, l, a, b):
        if i == l or a == b: return 0.0
        e = lambda u, v: float(u == v)
        return e(i,a)*e(l,b)+e(i,b)*e(l,a) - (e(i,a)+e(i,b)+e(l,a)+e(l,b))/(N-2) + 2/((N-1)*(N-2))
    A = []
    I = np.eye(n); J = np.ones((n, n))
    for i in range(n):
        z = I[i] - 1/N; o = np.ones(n)
        X = I + ka*(np.outer(o, z)+np.outer(z, o)) + be*(N*np.outer(z, z) - (I - J/N))
        T = np.array([[g(i, l, a, b) for l in range(n)] for a in range(n) for b in range(n)])
        A.append(np.block([[X, ep*T.T], [ep*T, np.eye(n*n)]]))
    return A, k2, lam

ok = True
for m, n in [(7,7),(8,8),(8,9),(8,10),(9,12),(10,15),(12,22)]:
    assert n*(1-math.cos(2*math.pi/m)) < 3
    th = min(math.acos(1-3/n), 2*math.pi/(m-.5))
    A, k2, lam = fam(n, th)
    psd = min(np.linalg.eigvalsh(M)[0] for M in A[:2])
    unit = abs(sum(A) - n*np.eye(n+n*n)).max()
    s = lambda j: math.sin(j*th)/math.sin(th)
    t = (1 - s(m) + s(m-1))/(2*(1-math.cos(th)))
    c = 1 - k2*t
    v = np.concatenate([np.ones(n), np.zeros(n*n)])
    err = 0
    for _ in range(5):
        x = v
        for i in random.sample(range(n), m): x = A[i] @ x
        err = max(err, abs(v@x/n - c))
    good = psd > -1e-9 and unit < 1e-9 and err < 1e-9 and c > 1 and lam <= 1+1e-12
    ok &= good
    print(m, n, "c_m=%.6f lam=%.4f minEig=%.1e unit=%.1e err=%.1e" % (c, lam, psd, unit, err), good, flush=True)
print("ALL OK" if ok else "FAIL")
