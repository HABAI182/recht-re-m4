"""One point n = 38: pair frames on words of length <= 3 and marked families whose marks are the first two letters of the 4-letter words.
 usage: n [options]    options: Tdrop=..  Ak=2|3  P=2|3  h2=<c list>  h1=<c list>  len of the short words s2=.. s1=.."""
from s31_k2_pos_mom import *
def mwords(h, head, xy, short):
    """patterns with h marks: 4-letter words head+xy, and the shorter words containing all marks with length in short"""
    r = [head+w for w in canon_tails(h) if canon(w, 0) in xy]
    for l in short: r += [w for w in rgs(l, h) if set(range(h)) <= set(w)]
    return sorted(r, key=lambda p: (len(set(p)), len(p), p))
def canon_tails(h): return rgs(2, h)
class Pt(Mom):
    def __init__(self, n, words, dr, mk, c, L=8, cab=None):
        self.n0 = self.n1 = n; self.d = self.e = 0; self.words, self.dr, self.mk = words, dr, mk; Mo = Model({f: list(v) for f, v in words.items()}, set(dr), mk); Mo.factor((), n); self.P = P = Prob(Mo, L, (0, float(c))); self.deg = [0]*len(Mo.blocks); self.off = []; o = 0
        N.USEDEN = False; N.DMAX = n
        for q, m, st in P.off: self.off.append(o); o += m*(m+1)//2
        self.nz = o
def config(o):
    p3 = rgs(3) if o.get('P3') == 'all' else [tuple(map(int, w)) for w in o.get('P3', '').split(',') if w]
    T = [(), (0,)]+([] if o.get('T') == '1' else [(0, 1)] if o.get('T') == '01' else [(0, 0)] if o.get('T') == '00' else [(0, 0), (0, 1)]); xy = [w for w in T if len(w) == 2]
    A = [w for l in range(int(o.get('Ak', 2))+1) for w in rgs(l, 1)]; P = [w for l in range(int(o.get('P', 2))+1) for w in rgs(l)]; P += p3; mk = []
    sh = lambda c: SHAPES[c]
    for h, head, key, s in ((2, (0, 1), 'h2', o.get('s2', '23')), (1, (0, 0), 'h1', o.get('s1', '123'))):
        pats = mwords(h, head, xy, [int(x) for x in s if x not in '-'])
        if h == 1: pats = sorted(set(pats)|{(0,)+w for w in rgs(3, 1) if canon(w, 0) in p3}, key=lambda p: (len(set(p)), len(p), p))
        for c in o.get(key, '0123'):
            if c == '-': continue
            c = int(c)
            for mu in sh(c):
                if feats(pats, c, mu, h): mk.append((h, c, mu, pats))
    S = W3+([w for w in rgs(4)] if o.get('S') == '4' else [w for w in rgs(4) if canon(w[2:], 0) in xy] if o.get('S') == '4x' else [])
    dr = set()
    for x in o.get('drop', '').split('+'):
        if x: f, l = x.split('/'); dr.add((f, tuple(map(int, l))))
    return dict(S0=S, Ak=A, T=T, P=P), dr, mk
if __name__ == '__main__':
    n = int(sys.argv[1]); t0 = time.time(); o = dict(x.split('=') for x in sys.argv[2:]); w, dr, mk = config(o); c = 189267193/10**8 if n == 38 else ((n**.5+1)/2)**.5; U = Pt(n, w, dr, mk, c, 8 if o.get('T') != '1' else 7); tb = time.time()-t0; U.solve(NS=1); sing = {}
    for b, r, A in U.mats():
        w_ = np.linalg.eigvalsh(A); k = int((w_ < 1e-8).sum())
        if k: sing[b['f'], b['mu'], b['h']] = k
    print(' '.join(sys.argv[1:]), [(b['f']+str(b['h'])+str(b['c']), m) for b, (_, m, _) in zip(U.P.M.blocks, U.P.off)], 'unk', U.nz, 'eq', U.ny, 'res %.0e' % U.res, 't=%.3e' % U.t, U.status, 'max %.1e' % np.abs(U.x).max(), 'sing', sing, 'build %.0fs' % tb, '%.0fs' % (time.time()-t0), flush=True)
