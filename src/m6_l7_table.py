"""re-solve L7 at one n with several moment scalings / tolerances; keep the run with the smallest |primal-dual|+residual"""
import sys, json; from m6_orbit_sdp import *
n = int(sys.argv[1]); out = {}; allv = {}   # scaling n^-len(p) removed: it returns wrong values (0.096 instead of 0.448 at n=100)
for s, nm in ((-1, 'lower'), (1, 'upper')):
    best = None
    for sn, sc in (('orbit', None), ('n^-k', lambda p, f: f**-len(set(p)))):
        for tol in (1e-9, 1e-7):
            r = solve_moment(blocks('L7', n), n, {tuple(range(6)): s*n**6}, tol, scale=sc)
            if not r['primal'] == r['primal'] or 'olved' not in r['status']: continue
            allv.setdefault(nm, []).append(r['primal']); q = abs(r['primal']-r['dual'])+r['rp']+r['rd']
            if best is None or q < best[0]: best = (q, dict(primal=r['primal'], dual=r['dual'], status=r['status'], scaling=sn, tol=tol, gap=abs(r['primal']-r['dual']), complementarity=r['comp'], res_primal=r['rp'], res_dual=r['rd'], seconds=round(r['time'], 2)))
    out[nm] = dict(best[1], spread_over_runs=max(allv[nm])-min(allv[nm]))
json.dump(out, open(W+'logs/m6_L7_%d.json' % n, 'w')); print(n, *['%s p=%.7f d=%.7f %s %s %.0e' % (k, v['primal'], v['dual'], v['status'], v['scaling'], v['complementarity']) for k, v in out.items()], flush=True)
