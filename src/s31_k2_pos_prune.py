"""Backward elimination of words / shapes; state in workspace/s31_scratch/prune_<tag>.json.   usage: tag n1 seconds threshold [start drops]"""
import os; os.environ.setdefault('S31_THREADS', '1')
from s31_k2_pos_cert import *; import json; from multiprocessing import Pool
def wcost(C):                          # rough kernel cost: diagonal dominance + Gram polynomials
    return C.U.cost()
def score(a):
    n1, drop = a
    try: C = Cert(n1, drop).solve(1e-8, 20.); return drop, C.t, wcost(C), C.U.sizes()
    except BaseException as e: return drop, -1., 0, repr(e)[:80]
if __name__ == '__main__':
    tag, n1, wall, thr = sys.argv[1], int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4]); F = SCR+r'\prune_%s.json' % tag; t0 = time.time()
    s = json.load(open(F)) if os.path.exists(F) else dict(drop=[x for x in sys.argv[5].split('+') if x and x != '-'], dead=[]); cur = score((n1, s['drop'])); print('start %.2e' % cur[1], cur[2:], flush=True); per = 0
    with Pool(int(os.environ.get('S31_PROCS', '3'))) as pool:
        while time.time()-t0+per < wall:
            t1 = time.time(); cf = (conf38 if n1 == 38 else conf37)(s['drop']); cand = [f+':'+st(w) for f in cf for w in cf[f][0] if len(w)]+[f+'/'+(st(m) or '0') for f in cf for m in cf[f][1]]; cand = [c for c in cand if c not in s['dead']]
            res = [r for r in pool.imap_unordered(score, [(n1, s['drop']+[c]) for c in cand])]; s['dead'] += [r[0][-1] for r in res if r[1] < thr]; good = sorted((r for r in res if r[1] >= thr), key=lambda r: -(cur[2]-r[2]+30)*(r[1]-thr))
            if not good: print('finished', flush=True); s['done'] = 1; json.dump(s, open(F, 'w')); break
            k = max(1, len(good)//3)
            while True:
                r = score((n1, s['drop']+[g[0][-1] for g in good[:k]]))
                if r[1] >= thr or k == 1: break
                k //= 2
            s['drop'] = r[0]; cur = r; per = time.time()-t1; json.dump(s, open(F, 'w')); print(len(cand), 'drop', r[0][-k:], '%.2e' % r[1], r[2], r[3], '%.0fs' % (time.time()-t0), flush=True)
