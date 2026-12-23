"""margin at one n after dropping words or shapes.  usage: n item item ...  ; item = +-joined drops, e.g. Ak:01+P2  (family:labels = word, family/shape digits = shape)"""
from s31_k2_pos_sdp import *
def spec(item):
    w = {f: list(v) for f, v in SPEC['full'][0].items()}; dr = set()
    for x in item.split('+'):
        if ':' in x: f, l = x.split(':'); w[f].remove(tuple(map(int, l)))
        elif '/' in x: f, l = x.split('/'); dr.add((f, tuple(map(int, l))))
    return w, dr
if __name__ == '__main__':
    n = int(sys.argv[1]); a, b = cn37()
    for it in sys.argv[2:]:
        w, dr = spec(it); P = Prob(Model(w, dr), 6, (0, a/2**17, b/2**17)); v = P.solve(n, n, 0); print(n, it, 'rank', P.rank, 'res %.0e' % P.res, 't=%.3e' % v[0], v[2], flush=True)
