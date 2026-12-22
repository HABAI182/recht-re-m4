"""k=2 weak-variance: sup L(T-Q) s.t. A_a>=0, T=sum_{a,b} A_b A_a^2 A_b <= I ;  conjecture: = 1-1/n.
(E_wo=(T-Q)/(n(n-1)), E_wr=T/n^2, so ||E_wo||<=||E_wr|| iff lam_max(T-Q) <= (1-1/n) lam_max(T).)
level 3: moments on words<=3, A_a-localizer on words<=2, (1-T)-localizer on words<=1.  Level 3+: A_a-localizer unchanged, optional extra spec.
usage: wv_k2_sdp.py checks | solve n [spec]"""
import sys, json, time
from ncsos_lib import *
import numpy as np
SP = {'L3': [('S0', '1', 3, False), ('Ak', 'Ak', 2, True), ('T', '1-T', 1, False)]}
SP['L3b'] = SP['L3']+[('Bk', '1-Ak', 2, True)]
SP['L3c'] = SP['L3b']+[('Ck', '1-Ak2', 2, True)]
SP['L4'] = [('S0', '1', 4, False), ('Ak', 'Ak', 3, True), ('T', '1-T', 2, False)]
def blocks(n, spec='L3'): return at_n(cached('wv_'+spec, SP[spec]), n)
def mats(blk, mom): return [(nm, np.array([[float(sum(c*mom[p] for p, c in d.items())) for d in R] for R in E])) for nm, X, B, E in blk]
def moments(A, psi, L):
    n, d, _ = A.shape; tot = {(): 1.0}; cnt = {(): 1}; vec = psi[None, :]; ws = [()]
    for l in range(L):
        vec = np.einsum('iab,wb->iwa', A, vec).reshape(-1, d); ws = [(i,)+x for i in range(n) for x in ws]
        for x, y in zip(ws, (vec@psi.conj()).real): p = canon(x); tot[p] = tot.get(p, 0)+y; cnt[p] = cnt.get(p, 0)+1
    return {p: tot[p]/cnt[p] for p in tot}
if __name__ == '__main__':
    t0 = time.time()
    if sys.argv[1] == 'checks':
        for n in (3, 4, 6, 8): print('n', n, [(b[0], len(b[2])) for b in blocks(n)])
        for n in (3, 6, 100):
            s = n**-.5; ok = []       # scalar point A=n^{-1/2} I: T=I, Q=1/n
            for nm, X, B, E in blocks(n):
                M = np.array([[float(sum(c*s**len(p) for p, c in d.items())) for d in R] for R in E]); ok.append((nm, round(float(np.linalg.eigvalsh(M)[0]/max(1, abs(M).max())), 12)))
            print('n', n, 'scalar point objective', n*(n-1)*s**4, 1-1/n, 'min eigs', min(x for _, x in ok))
        rng = np.random.default_rng(1)
        for n, d, r in ((3, 2, 1), (3, 3, 2), (4, 3, 1), (4, 2, 2), (5, 2, 2)):
            V = rng.normal(size=(n, d, r)); A = np.einsum('iar,ibr->iab', V, V); Pm = sum(a@a for a in A); T = sum(a@Pm@a for a in A); A = A/np.linalg.eigvalsh(T)[-1]**.25; Pm = sum(a@a for a in A); T = sum(a@Pm@a for a in A); W = T-sum(a@a@a@a for a in A)
            w, U = np.linalg.eigh(W); mom = moments(A, U[:, -1], 6); print((n, d, r), 'lam_max(W)=%.10f moment objective=%.10f  <=1-1/n: %s, feasible: min eig %.1e' % (w[-1], n*(n-1)*mom[(0, 1, 1, 0)], w[-1] <= 1-1/n, min(np.linalg.eigvalsh(M)[0] for _, M in mats(blocks(n), mom))))
    else:
        n = int(sys.argv[2]); sp = sys.argv[3] if len(sys.argv) > 3 else 'L3'
        if '+' in sp or sp not in SP: SP[sp] = eval(sp); 
        r = solve_moment(blocks(n, sp) if sp in ('L3',) else at_n(build(SP[sp]), n), n, {(0, 1, 1, 0): n*(n-1)}, 1e-9)
        print(json.dumps({'n': n, 'spec': sp, **{k: r[k] for k in ('primal', 'dual', 'status', 'time', 'comp', 'rp', 'rd')}, 'target': 1-1/n, 'excess': r['primal']-1+1/n}), flush=True)
