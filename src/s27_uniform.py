"""One set of coefficients for a whole range of n.  usage: mode(P|noP) n0 n1 degree basis(x|n) [bound] ; reports t at the nodes and re-solves nothing: checks every integer n by eigenvalues."""
import s27_fit as FT; from s27_fit import *; from fractions import Fraction as Fr
DW = {('P', (0, 0)), ('Ak', (K, K)), ('Ak', (0, K)), ('Ak', (0, 0))}
CN = (Fr(188192, 100000), Fr(1092, 100000))              # c(n) = CN0 + CN1 (n - 37), upper bound for sqrt((sqrt n+1)/2) on 3..37 (checked exactly below)
def cfun(n): return float(CN[0]+CN[1]*(n-37))
def bas(kind, d, n0, n1):
    if kind == 'x': u = lambda n: (2/n-1/n0-1/n1)/(1/n0-1/n1)
    elif kind == 'n': u = lambda n: (2*n-n0-n1)/(n1-n0)
    else: return lambda n: [n**(-i/2) for i in range(d+1)]
    return lambda n: [float(np.cos(i*np.arccos(np.clip(u(n), -1, 1)))) for i in range(d+1)]
def nodes(n0, n1): return sorted({n0, n0+1, n0+2, n0+4, n0+7, (n0+n1)//2-3, (n0+n1)//2+2, n1-10, n1-6, n1-3, n1-1, n1})
def check(z, B, ns, noP):
    FK = freekeys(not noP); out = {}
    for n in ns: BB, _ = nodal(n, cfun(n), FK, noP); v = np.append(z@np.array(B(n)), 1.); out[n] = min(np.linalg.eigvalsh(T@v)[0] for _, _, _, T in BB)
    return out
if __name__ == '__main__':
    for n in range(3, 38): c = CN[0]+CN[1]*(n-37); assert 2*c*c >= 1 and (2*c*c-1)**2 >= n
    noP = sys.argv[1] == 'noP'; n0, n1, d = map(int, sys.argv[2:5]); kind = sys.argv[5]; FT.DROPW = set() if 'full' in sys.argv else {w for w in DW if not (noP and w[0] == 'P')}; t = time.time(); B = bas(kind, d, n0, n1)
    v = FT.solve(nodes(n0, n1), cfun, B, noP=noP, bound=100., tl=70); ck = check(v[1], B, range(n0, n1+1), noP); w = min(ck, key=ck.get)
    print(sys.argv[1:], 't=%.3e' % v[0], v[2], 'min over all integers %.2e at n=%d' % (ck[w], w), 'max|z| %.1e' % np.abs(v[1]).max(), '%.0fs' % (time.time()-t), flush=True)
    pickle.dump((sys.argv[1:], v, ck), open(r'D:\AutoMath\recht_re4\workspace\scratch\s27\u_%s.pkl' % '_'.join(sys.argv[1:6]), 'wb'))
