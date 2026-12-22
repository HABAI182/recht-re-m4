"""Pruned Level 4 test at one n. usage: n c spec ; spec picks the extra words"""
import sys, time; import s27_sdp as S; from s27_sdp import *
n, c, spec = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3]; t = time.time()
nl = lambda w: len(set(w)-{K}); rep = lambda w: any(x == y for x, y in zip(w, w[1:]))      # number of letters ; has an adjacent repeat
SPEC = {   # family -> predicate on the words above the Level 3 length
 'full': lambda f, w: True,
 'noP3': lambda f, w: f != 'P',
 'rep': lambda f, w: rep(w) if f in ('S0', 'P') else True,
 'repP': lambda f, w: {'S0': rep(w), 'P': False}.get(f, True),
 'inj3': lambda f, w: nl(w) <= 3,
 'inj2': lambda f, w: nl(w) <= 2}
base = {'S0': 3, 'Ak': 2, 'T': 1, 'P': 2}; S.KEEP = lambda f, w: len(w) <= base[f] or SPEC[spec](f, w)
v = solve(n, ['S0', 'Ak', 'T', 'P'], c, rng={'S0': (0, 4, 0), 'Ak': (0, 3, 1), 'T': (0, 2, 0), 'P': (0, 3, 0)}, a=(1., 0.)); print(n, spec, 'margin %.3e' % v[0], v[1], [i[4] for i in v[3]], '%.0fs' % (time.time()-t), flush=True)
