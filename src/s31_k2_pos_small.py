"""Point feasibility at small n for low level word sets.  usage: n spec"""
from s31_k2_pos_node import *
W2 = [w for l in range(3) for w in rgs(l)]; A1 = [w for l in range(2) for w in rgs(l, 1)]
S = {'L2': (dict(S0=W2, Ak=A1, T=[()], P=T1), 4), 'L2noP': (dict(S0=W2, Ak=A1, T=[()]), 4),
 'L25': (dict(S0=W3, Ak=A2, T=[()], P=T1), 6), 'L25x': (dict(S0=W2+[(0, 0, 0), (0, 1, 1), (0, 1, 0), (0, 0, 1)], Ak=A2, T=T1, P=P2), 6),
 'L3x': (dict(S0=[w for w in W3 if len(set(w)) < 3], Ak=A2, T=T1, P=P2), 6), 'L3': (SPEC['full'][0], 6)}
if __name__ == '__main__':
    n = int(sys.argv[1]); s = sys.argv[2]; a, b = cn37(); w, L = S[s]; c = float(sys.argv[3]) if len(sys.argv) > 3 else a/2**17+b/2**17*n
    if len(sys.argv) > 3: a, b = c*2**17, 0
    import s31_k2_pos_node as N; N.USEDEN = False
    P = Prob(Model({f: list(v) for f, v in w.items()}), L, (0, a/2**17, b/2**17)); x0, Nz, res, _ = nullspace(P, n, n, 0, basis=lambda *a: [1.]); 
    if res > 1e-7: print(n, s, 'identity unsolvable %.1e' % res); sys.exit()
    v = nodesolve(P, n, n, 0, [n], x0, Nz, basis=lambda *a: [1.]); print(n, s, 'c %.4f' % c, 'blocks', [m for _, m, _ in P.off], 'free', Nz.shape[1], 't=%.3e' % v[0], v[2], flush=True)
