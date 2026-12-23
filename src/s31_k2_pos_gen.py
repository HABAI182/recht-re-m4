"""Common solver for both regimes: pair frames (S0, Ak, T, P) and one-mark families of S0.
 A configuration is a set of keys  F:word  and  F/shape , F in S, M (one mark), A, T, P."""
from s31_k2_pos_mom import *
KEY = {'S': 'S0', 'A': 'Ak', 'T': 'T', 'P': 'P'}
def st(w): return ''.join(map(str, w))
def tup(s): return tuple(map(int, s))
class Gen(Mom):
    def __init__(self, n0, n1, d, conf, cn, L, zero=()):
        """conf: dict F -> (words, shapes)"""
        self.n0, self.n1, self.d, self.e, self.conf = n0, n1, d, d, conf; self.zero = zero
        W = {KEY[f]: sorted(conf[f][0], key=lambda p: (len(set(p)), len(p), p)) for f in KEY if conf[f][0]}; dr = {(KEY[f], mu) for f in KEY for c in range(5) for mu in SHAPES[c] if mu not in conf[f][1]}
        pm = sorted(conf['M'][0], key=lambda p: (len(set(p)), len(p), p)); mk = [(1, sum(mu), mu, pm) for c in range(4) for mu in SHAPES[c] if mu in conf['M'][1] and feats(pm, c, mu, 1)]; pd = sorted(conf['D'][0], key=lambda p: (len(set(p)), len(p), p)); mk += [(2, sum(mu), mu, pd) for c in range(3) for mu in SHAPES[c] if mu in conf['D'][1] and feats(pd, c, mu, 2)]
        Mo = Model(W, dr, mk); Mo.factor(set(zero), n0); self.P = P = Prob(Mo, L, cn); self.deg = [d-1 if b['z'] else d for b in Mo.blocks]; self.off = []; o = 0; N.USEDEN = False; N.DMAX = n0
        for (q, m, st_), g in zip(P.off, self.deg): self.off.append(o); o += m*(m+1)//2*(g+1)
        self.nz = o
    def sizes(self): return ' '.join('%s%s%s%s:%d' % (b['f'][0], '*'*(b['sum']*b['h']), st(b['mu']) or '0', "'" if b['z'] else '', m) for b, (_, m, _) in zip(self.P.M.blocks, self.P.off))
    def cost(self): return sum((g+1)*m**3 for g, (_, m, _) in zip(self.deg, self.P.off))
def conf38(drop=()):
    c = dict(S=(W3, [m for c in range(4) for m in SHAPES[c]]), M=([w for l in range(1, 4) for w in rgs(l, 1) if 0 in w]+[(0,)+w for w in rgs(3, 1)], [m for c in range(4) for m in SHAPES[c]]), A=(A2, [m for c in range(3) for m in SHAPES[c]]), T=([(), (0,), (0, 1)], [m for c in range(3) for m in SHAPES[c]]), P=(W3, [m for c in range(4) for m in SHAPES[c]]), D=([], []))
    return apply(c, drop)
def conf37(drop=()):
    c = dict(S=(W3, [m for c in range(4) for m in SHAPES[c]]), M=([w for l in range(1, 4) for w in rgs(l, 1) if 0 in w], [m for c in range(3) for m in SHAPES[c]]), A=(A2, [m for c in range(3) for m in SHAPES[c]]), T=(T1, [(), (1,)]), P=(P2, [m for c in range(3) for m in SHAPES[c]]), D=([w for l in (2, 3) for w in rgs(l, 2) if {0, 1} <= set(w)], [(), (1,)]))
    return apply(c, drop)
def apply(c, drop):
    c = {f: ([w for w in a if f+':'+st(w) not in drop], [m for m in b if f+'/'+(st(m) or '0') not in drop]) for f, (a, b) in c.items()}
    for w in drop: assert w[0] in 'SMATPD' and w[1] in ':/', w
    return c
ZERO0 = (('T', (1,), 0), ('S0', (2, 1), 0), ('S0', (1, 1, 1), 0))
LO = int(os.environ.get('LO', '2'))
def make(n1, drop, d=4, zero=None):
    zero = (ZERO0 if LO == 2 else ()) if zero is None else zero
    if n1 == 38:
        return Gen(38, 38, 0, conf38(drop), (0, 1.89267193), 8)
    a, b = cn37(); return Gen(LO, 37, d, conf37(drop), (0, a/2**17, b/2**17), 6, zero)
def solve(n1, drop, **k): U = make(n1, drop, **k); U.solve(NS=1 if n1 == 38 else 24); return U
if __name__ == '__main__':
    t0 = time.time(); drop = [x for x in sys.argv[3].split('+') if x and x != '-']; kw = {}
    if len(sys.argv) > 4: kw['zero'] = ZERO0+tuple(('S0', tup(x), 1) for x in sys.argv[4].split(',') if x)
    U = solve(int(sys.argv[1]), drop, d=int(sys.argv[2]), **kw); s = {}
    for b, r, A in U.mats():
        w_ = np.linalg.eigvalsh(A); k = int((w_ < 1e-8).sum())
        if k: s[b['f'], b['mu'], b['h'], r] = k
    print(' '.join(sys.argv[1:]), U.sizes(), 'unk', U.nz, 'eq', U.ny, 'res %.0e' % U.res, 't=%.3e' % U.t, U.status, 'sing', s if len(s) < 7 else len(s), '%.0fs' % (time.time()-t0), flush=True)
