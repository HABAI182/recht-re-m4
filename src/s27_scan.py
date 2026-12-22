"""Level 3 + P <= c n scan. usage: c-mode(const|own|none) n,n,..   ('margin' > 0 means feasible at that n)"""
import sys; from s27_sdp import *
for n in map(int, sys.argv[2].split(',')):
    c = {'const': 1.89267193, 'own': ((n**.5+1)/2)**.5, 'none': 0}[sys.argv[1]]; f = ['S0', 'Ak', 'T']+(['P'] if c else [])
    r = [solve(n, f, c, a=a) for a in ((1., 0.), (.5, 0.), (0., 0.))]; print(sys.argv[1], n, 'c %.4f' % c, ' '.join('%.3e/%s' % (v[0], v[1][:6]) for v in r), flush=True)
