"""Theorems B, C, L of Channel 16. usage: B | C | L n seed | cuts n"""
import sys, json, math; from fractions import Fraction as Fr
import numpy as np
j = sys.argv[1]
if j == 'C':
    import sympy as sp
    r = sp.symbols('r', positive=True); m = N = r**2; n = 2*r**2; q = sp.Rational(1, 3); y = 1-q; x = 1/r; p = N*r/18; s = p/(m*x)     # rank one: A_b = sqrt(s) v_b v_b^T, w w^T
    Pf = N*y; Pe = p+N*q; Ps = m*s*(1-x)/(m-1); vPv = x*Pe+(1-x)*Ps; wPw = y*Pf+q*Pe; Tf = N*y*wPw; Te = m*s*x*vPv+N*q*wPw; Ts = m*s*(1-x)/(m-1)*vPv; Q = N*y
    for nm, d in (('T_phi-T_eta', Tf-Te), ('T_phi-T_std', Tf-Ts)): a, b = sp.fraction(sp.factor(sp.together(d))); print(nm, sp.factor(a), '/', sp.factor(b), 'coeffs in r-2:', sp.Poly(sp.expand(a.subs(r, r+2)), r).all_coeffs(), sp.Poly(sp.expand(b.subs(r, r+2)), r).all_coeffs())
    d = sp.simplify(Q/Tf); print('1-ratio = Q/T =', sp.factor(d), ' n^1.5*limit =', sp.limit(d*n**sp.Rational(3, 2), r, sp.oo), ' sup over r>=2 is the limit:', sp.simplify(sp.limit(d*r**3, r, sp.oo)))
    print('upper side: 1-rho_n >= 1/(n kappa_n) = 2/(n(sqrt n+1)): from T_psi<=|P^(1/2)..| chain; compare', [(k, 2/(k*(math.sqrt(k)+1)), 1/k) for k in (4, 100, 10000)])
elif j == 'B':
    rng = np.random.default_rng(0); worst = 9; k = 0
    while k < 4000:                                   # H_a >= -I, sum H=0, sum H^2 <= n I
        n, d = rng.integers(2, 9), rng.integers(2, 5); H = rng.normal(size=(n, d, d)); H = H+H.transpose(0, 2, 1); H = H-H.mean(0); t = min(-1/np.linalg.eigvalsh(H).min(), (n/np.linalg.eigvalsh(sum(h@h for h in H))[-1])**.5); A = np.eye(d)+t*H; P = sum(a@a for a in A); T = sum(a@P@a for a in A); Q = sum(a@a@a@a for a in A); worst = min(worst, np.linalg.eigvalsh(n*Q-T)[0]); k += 1
        S = P-n*np.eye(d); R = sum(t*t*n*(h@h)@(2*np.eye(d)+t*h)@(2*np.eye(d)+t*h)-t*t*h@S@h for h in H); assert np.abs(R-(n*Q-T)).max() < 1e-8*(1+np.abs(R).max())
    print('Theorem B: nQ-T = n sum H^2(2+H)^2 - sum H S H verified on', k, 'tuples; min eig of nQ-T: %.2e' % worst)
elif j == 'cuts':
    import ncsos_lib as NL
    from ncsos_lib import *
    import wv_k2_sdp
    n = int(sys.argv[2]); L3 = cached('wv_L3', None); o_ = NL.middle_terms; cuts = {'none': None, 'ch16 sqrt((sqrt(n+1)+1)/2)': ((n+1)**.5/2+.5)**.5, 'sharp sqrt((sqrt n+1)/2)': (n**.5/2+.5)**.5}; NL.middle_terms = lambda X: [(1, ()), (-1, ('m0', 'm0'))] if X == 'c-P' else o_(X)
    for nm, c in cuts.items():
        B = at_n(L3, n)
        if c:
            one = at_n(build([('one', '1', 2, False)]), n); PP = at_n(build([('P', 'c-P', 2, False)]), n)    # c - P = (c-1) + (1-P)
            for (a, X, bs, E), (_, _, bs2, E1) in zip(PP, one):
                assert bs == bs2; B.append((a, X, bs, [[{p: E[i][k].get(p, 0)+(c-1)*E1[i][k].get(p, 0) for p in set(E[i][k]) | set(E1[i][k])} for k in range(len(bs))] for i in range(len(bs))]))
        r = solve_moment(B, n, {(0, 1, 1, 0): n*(n-1)}, 1e-9, scale=lambda p, f: f**(-len(p)/2)); s = []
        if c is None:                                 # GNS ranks at the Level-3 optimum
            for a, X, bs, E in B:
                if X == '1': M = np.array([[float(sum(co*r['mom'][p] for p, co in d.items())) for d in R] for R in E]); D = np.diag(M).clip(1e-30)**-.5; w = np.linalg.eigvalsh(M*D[:, None]*D); s.append('%s rank %d/%d' % (a, (w > 1e-5*w[-1]).sum(), len(w)))
        print(n, nm, 'excess %.3e' % (r['primal']-1+1/n), r['status'], s, flush=True)
elif j == 'L':                                        # Theorem L, constructive: extract genuine matrices from a generic level-3 feasible point
    from ncsos_lib import *; import wv_k2_sdp as KS, itertools
    n = int(sys.argv[2]); rng = np.random.default_rng(int(sys.argv[3])); B = KS.blocks(n, 'L3'); obj = {(0, 1, 1, 0): n*(n-1)}
    for p in ((0, 1, 0, 1), (0, 0), (0, 1, 2, 1, 0), (0, 0, 1), (0, 1, 0)):
        if len(set(p)) <= n: obj[p] = rng.normal()
    r = solve_moment(B, n, obj, 1e-9); mom = dict(r['mom']); gen = {}
    for _ in range(60):                               # average with moments of genuine random tuples: interior point, well conditioned
        d = 5; X = rng.normal(size=(n, d, d)); A = np.einsum('iab,icb->iac', X, X)*rng.exponential(size=(n, 1, 1)); P = sum(a@a for a in A); T = sum(a@P@a for a in A); A = A/(1.1*np.linalg.eigvalsh(T)[-1])**.25; ps = rng.normal(size=d); g = KS.moments(A, ps/np.linalg.norm(ps), 6)
        for p, x in g.items(): gen[p] = gen.get(p, 0)+x/60
    print('largest optimum moment %.3g' % max(abs(x) for x in mom.values()), r['status']); mom = {p: .5*mom[p]+.5*gen[p] for p in mom}; L = lambda w: mom[canon(w)]; ws = [w for l in range(4) for w in itertools.product(range(n), repeat=l)]; G = np.array([[L(u[::-1]+v) for v in ws] for u in ws]); w, U = np.linalg.eigh(G); k = w > 1e-12; V = (U[:, k]*w[k]**.5).T      # columns = GNS vectors of the words
    ix = {x: i for i, x in enumerate(ws)}; q2 = [ix[x] for x in ws if len(x) <= 2]; u, s, _ = np.linalg.svd(V[:, q2], full_matrices=True); r2 = (s > 1e-7).sum(); u2 = u[:, :r2]; u3 = u[:, r2:]; As = []; mn = 9
    for a in range(n):
        X = np.linalg.lstsq((u2.T@V[:, q2]).T, V[:, [ix[(a,)+ws[i]] for i in q2]].T, rcond=1e-12)[0].T; Ah = u2.T@X; Ah = (Ah+Ah.T)/2; R = u3.T@X; mn = min(mn, np.linalg.eigvalsh(Ah)[0]); dl = 1e-9; Ap = Ah+dl*np.eye(r2); C = R@np.linalg.solve(Ap, R.T); As.append(np.vstack([np.hstack([u2, u3])@M for M in [np.block([[Ap, R.T], [R, C+dl*np.eye(len(C))]])]])@np.hstack([u2, u3]).T)
    f = V[:, 0]; P = sum(a@a for a in As); T = sum(a@P@a for a in As); W = T-sum(a@a@a@a for a in As); v1 = np.linalg.qr(V[:, [ix[x] for x in ws if len(x) <= 1]])[0]
    print('n', n, 'dim', len(f), 'V2', r2, 'min eig A %.1e' % min(np.linalg.eigvalsh(a)[0] for a in As), 'min eig compressed %.1e' % mn, '<W>_phi %.6f vs L(W) %.6f' % (f@W@f, n*(n-1)*mom[(0, 1, 1, 0)]), 'max eig of T on V1 %.6f' % np.linalg.eigvalsh(v1.T@T@v1)[-1], 'full lam_max(T) %.3g' % np.linalg.eigvalsh(T)[-1])
