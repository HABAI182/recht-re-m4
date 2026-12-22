"""critical cut constant at n: largest c with a strictly feasible certificate (needs >= sqrt((sqrt n+1)/2)).  usage: n spec..."""
from s27_schur import *
def ccrit(n, f, lo=1.86, hi=1.91, it=9):
    ob = {(): n*(n-1), (0, 1, 1, 0): -n*(n-1)}; C.S.blocks = lambda n, fams, c, *a: blocks2(n, fams, c)
    for _ in range(it):
        m = (lo+hi)/2; v = C.prob(n, f.split(','), m, [], ob)
        if v[0] > 0: lo = m
        else: hi = m
    return lo, hi, v[1]
if __name__ == '__main__':
    n = int(sys.argv[1])
    for f in sys.argv[2:]: t = time.time(); print(n, f, 'c_crit %.5f %.5f' % ccrit(n, f)[:2], 'needed %.5f' % ((n**.5+1)/2)**.5, '%.0fs' % (time.time()-t), flush=True)
