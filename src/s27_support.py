"""Greedy search for a minimal word support at one n (strict feasibility t > thr).  usage: n seed noP(0/1)"""
import random; import s27_fit as FT; from s27_fit import *
own = lambda n: ((n**.5+1)/2)**.5
def tval(n, D, noP=False): FT.DROPW = set(D); FT._CG.clear(); v = solve([n], own, lambda n: [1.], noP=noP); return v[0], v[2]
def cands(noP): return [(f, w) for f in DEG if not (noP and f == 'P') for w in reps(f) if w]
if __name__ == '__main__':
    n, seed, noP = int(sys.argv[1]), int(sys.argv[2]), bool(int(sys.argv[3])); r = random.Random(seed); L = cands(noP); t0 = time.time(); base = tval(n, [], noP)
    single = {c: tval(n, [c], noP)[0] for c in L}
    if seed == 0: print(n, 'base %.2e' % base[0], ' '.join('%s%s:%.1e' % (f, ''.join(map(str, w)), t) for (f, w), t in single.items()), flush=True)
    order = sorted([c for c in L if single[c] > 1e-7], key=lambda c: -len(c[1])+r.random()*2); D = []
    for c in order:
        if time.time()-t0 > 90: break
        if tval(n, D+[c], noP)[0] > 1e-7: D.append(c)
    print(n, 'seed', seed, 'noP', noP, 'removed', [f+':'+''.join(map(str, w)) for f, w in D], 't=%.2e' % tval(n, D, noP)[0], '%.0fs' % (time.time()-t0), flush=True)
