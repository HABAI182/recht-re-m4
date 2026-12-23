"""Point certificate: dyadic (or small-denominator) solutions near the analytic centre.  Unimodular (over Z[1/2]) column elimination of E gives a
 particular solution and a basis of the null lattice; LLL and nearest-plane rounding make the correction small.   usage: python s31_k2_pos_lat.py  -> null.pkl"""
import sys, os; sys.path.append(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'workspace', 's31_scratch', 'pylib'))
from s31_k2_pos_round import *; import heapq
TWO = 0                                # 1: work over Z[1/2]; 0: over Z, so that the null basis is saturated
def odd(x): x = abs(x); return (x >> v2(x) if TWO else x) if x else 0
def column_reduce(rows, nv, wall=60.):
    """rows: [(dict, rhs)].  columns c = (entries by row | combination of variables), integers up to powers of 2.  returns pivots [(row, col)], null columns"""
    t0 = time.time(); E = [{} for _ in range(nv)]; U = [{v: 1} for v in range(nv)]; R = {i: set() for i in range(len(rows))}
    for i, (r, b) in enumerate(rows):
        for v, c in r.items(): E[v][i] = c; R[i].add(v)
    act = set(range(nv)); piv = []; H = [(len(s), i) for i, s in R.items()]; heapq.heapify(H); done = set()
    def comb(j, a, p, q):                 # col_j <- a col_j + q col_p, then remove common power of 2
        for D, tr in ((E, 1), (U, 0)):
            d, s = D[j], D[p]
            if a != 1:
                for k in d: d[k] *= a
            for k, x in s.items():
                y = d.get(k, 0)+q*x
                if y:
                    if tr and k not in d: R[k].add(j)
                    d[k] = y
                elif k in d:
                    del d[k]
                    if tr: R[k].discard(j)
        t = 0
        for D in (E, U):
            for x in D[j].values(): t |= x
        t = v2(t) if t and TWO else 0
        if t:
            for D in (E, U):
                for k in D[j]: D[j][k] >>= t
    while H:
        l, i = heapq.heappop(H)
        if i in done: continue
        cur = {v for v in R[i] if v in act}
        if len(cur) != l: heapq.heappush(H, (len(cur), i)); continue
        done.add(i)
        while len(cur) > 1:
            if time.time()-t0 > wall: raise TimeoutError(len(done))
            p = min(cur, key=lambda v: (odd(E[v][i]), len(E[v])+len(U[v]))); cp = E[p][i]; op = odd(cp)
            for j in list(cur):
                if j == p: continue
                c = E[j][i]
                if c % op == 0:           # exact elimination with a dyadic factor
                    e1, e2 = v2(c), v2(cp); s = max(0, e2-e1)*TWO; q = -(c << s)//cp; comb(j, 1 << s, p, q); cur.discard(j)
                else:                     # reduce the odd part modulo op, using a power of 2 that makes the remainder small
                    c1 = c >> v2(c); e1, e2 = v2(c), v2(cp); s = max(0, e2-e1)*TWO; c2 = c << s; q = round(Fr(c2, cp)); comb(j, 1 << s, p, -q)
                    if i not in E[j]: cur.discard(j)
        if cur: p = cur.pop(); act.discard(p); piv.append((i, p))
    null = [U[v] for v in act]; assert all(not E[v] for v in act); return piv, E, U, null
if __name__ == '__main__':
    cab = (15505, 0, 8192); C = Cert(38, drops('p'), cab=cab); rows = [(r, b) for r, b, _, _ in C.rows]; t0 = time.time(); piv, E, U, null = column_reduce(rows, C.nv, float(sys.argv[1]) if len(sys.argv) > 1 else 60.)
    bits = [max(abs(x).bit_length() for x in d.values()) for d in null]; print('pivots', len(piv), 'null', len(null), 'bits max', max(bits), 'median', sorted(bits)[len(bits)//2], 'support', sorted(map(len, null))[len(null)//2], '%.0fs' % (time.time()-t0))
    from collections import Counter; print('odd pivots', Counter(odd(E[p][i]) for i, p in piv).most_common(20)); pickle.dump((cab, piv, E, U, null), open(SCR+r'\null.pkl', 'wb'))
