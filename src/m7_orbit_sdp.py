"""L7 NC-SOS SDP for Recht-Re m=7 (first inequality).  Same blocks as m=6 (workspace/blocks_m6_L7.pkl), objective y_{abcdefg}.
Normalisation sum A_i <= I, W_7 = n^7 m(abcdefg).  lower = sup(-W_7), upper = sup(+W_7); the inequality is certified when both are <= 1.
usage: m7_orbit_sdp.py sanity | table [workers] [n ...] | one n"""
import sys, json, time, subprocess, os
from concurrent.futures import ThreadPoolExecutor
from m6_orbit_sdp import *
OBJ = tuple(range(7)); NS = [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 25, 31, 32, 100]
DESA = {7: Fr(-337, 216), 8: Fr(-64, 49), 9: Fr(-559, 512), 10: Fr(-664, 729), 11: Fr(-757, 1000), 12: Fr(-832, 1331)}
def one(n):
    """each side: two moment scalings x two tolerances; keep the run with the smallest gap + residuals, and report the spread of the solved runs"""
    blk = blocks('L7', n); out = {'n': n}
    for s, nm in ((-1, 'lower'), (1, 'upper')):
        best = None; vals = []
        for sn, sc in (('orbit', None), ('n^-k', lambda p, f: f**-len(set(p)))):
            for tol in (1e-9, 1e-7):
                r = solve_moment(blk, n, {OBJ: s*n**7}, tol, scale=sc)
                if r['primal'] != r['primal'] or 'olved' not in r['status']: continue
                vals.append(r['primal']); q = abs(r['primal']-r['dual'])+r['rp']+r['rd']
                if best is None or q < best[0]: best = (q, dict(primal=r['primal'], dual=r['dual'], status=r['status'], scaling=sn, tol=tol, complementarity=r['comp'], res_primal=r['rp'], res_dual=r['rd'], seconds=round(r['time'], 2)))
        out[nm] = dict(best[1], spread=max(vals)-min(vals), runs=len(vals)) if best else None
    return out
def sanity():
    ok = True; res = {}
    for n in range(7, 13):
        mom = desa_moments(n, 7); v = n**7*mom[OBJ]; me = min(np.linalg.eigvalsh(M)[0] for _, M in blockmats(blocks('L7', n), mom, n))
        good = v == DESA[n] and me > -1e-9; ok &= good; res['desa_%d' % n] = [str(v), float(me), bool(good)]; print('De Sa n', n, 'W =', v, 'expected', DESA[n], 'min block eig %.1e' % me, good, flush=True)
    for n in (7, 10, 100):              # scalar point y_w = n^-|w| : value exactly +1 and exactly feasible (all blocks zero or rank one with positive diagonal)
        bad = []
        for name, X, B, E in blocks('L7', n):
            M = [[sum(Fr(c, n**len(p)) for p, c in d.items()) for d in R] for R in E]; z = all(x == 0 for R in M for x in R)
            if name == 'Ak_0': z = M[0][0] > 0 and all(M[i][j]*M[0][0] == M[i][0]*M[0][j] for i in range(len(B)) for j in range(len(B)))
            if not z: bad.append(name)
        v = n**7*Fr(1, n**7); good = not bad and v == 1; ok &= good; res['scalar_%d' % n] = good; print('scalar point n', n, 'value', v, 'feasible', not bad, flush=True)
    return ok, res
if __name__ == '__main__':
    a = sys.argv; t0 = time.time()
    if a[1] == 'one': print(json.dumps(one(int(a[2]))))
    elif a[1] == 'sanity':
        ok, res = sanity(); json.dump(dict(ok=bool(ok), checks=res), open(W+'m7_sanity.json', 'w'), indent=1); print('SANITY', 'PASS' if ok else 'FAIL', '%.1fs' % (time.time()-t0)); sys.exit(not ok)
    elif a[1] == 'table':
        k = int(a[2]) if len(a) > 2 else 5; ns = [int(x) for x in a[3:]] or NS
        def job(n):
            p = subprocess.run([sys.executable, __file__, 'one', str(n)], capture_output=True, text=True, timeout=300)
            if p.returncode: return dict(n=n, error=p.stderr[-400:])
            r = json.loads(p.stdout); print(n, *['%s p=%.8f d=%.8f spread %.0e %s' % (s, r[s]['primal'], r[s]['dual'], r[s]['spread'], r[s]['status']) if r[s] else s+' FAILED' for s in ('lower', 'upper')], flush=True); return r
        with ThreadPoolExecutor(k) as ex: rows = list(ex.map(job, ns))
        f = W+'m7_L7_table.json'; old = {r['n']: r for r in json.load(open(f))} if os.path.exists(f) else {}; old.update({r['n']: r for r in rows})
        json.dump([old[n] for n in sorted(old)], open(f, 'w'), indent=1); print('# %.1fs' % (time.time()-t0))
