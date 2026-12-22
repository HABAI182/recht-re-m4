"""Exact audit of Channel 16 (k=2 weak variance).  usage: wv_k2_refute_verify.py JOB   jobs: irr100 irr52 rat52 rat100 rat100b rank1 closed conjS lemmaK xslip
P=sum A^2, Q=sum A^4, T=sum_b A_b P A_b, W=T-Q.  Conjecture: lam_max(W) <= (1-1/n) lam_max(T)."""
import sys, json, time, math
from fractions import Fraction as Fr
OUT = r'D:\AutoMath\recht_re4\workspace\logs\s16_ref_%s.json'
import numpy as np
# ---------- scalar (block) formulas, exact in Fraction.  class1: A_b = phi phi^T*al + sqrt(s) v_b v_b^T (|v_b|=1, <v_b,eta>^2=x), class2: g*w w^T, w=(sqrt y, +-sqrt q)
def scalars(m, N, x, s, q, g=Fr(1), al=Fr(1)):
    x, s, q = Fr(x), Fr(s), Fr(q); y = 1-q; n = m+N; Pf = m*al**2+N*y*g**2; Pe = m*s*x+N*q*g**2; Ps = m*s*(1-x)/(m-1); vPv = x*Pe+(1-x)*Ps; wPw = y*Pf+q*Pe
    T = dict(phi=m*al**2*Pf+N*y*g**2*wPw, eta=m*s*x*vPv+N*q*g**2*wPw, std=m*s*(1-x)/(m-1)*vPv); Qf = m*al**4+N*y*g**4
    return n, T, Qf, T['phi']-Qf
def report(m, N, x, s, q, g=Fr(1), al=Fr(1)):
    n, T, Q, W = scalars(m, N, x, s, q, g, al); top = max(T.values()); r = W/top
    return dict(n=n, d=m+1, T={k: str(v) for k, v in T.items()}, lam_max_T=str(top), top_is_phi=top == T['phi'], W_phi=str(W), ratio=float(r), target=1-1/n, excess=float(r-(1-Fr(1, n))), refutes=r > 1-Fr(1, n))
# ---------- genuinely rational matrices on R phi + R^m :  class1 al*phi phi^T + tau (e_b+gam 1)(e_b+gam 1)^T, class2 g (a phi +- c 1)(...)^T
def ratmat(m, N, gam, tau, a, c, g=1, al=1, brute=False, ldlt=True):
    gam, tau, a, c, g, al = map(Fr, (gam, tau, a, c, g, al)); n = m+N; d = m+1; t0 = time.time()
    e = [];
    for b in range(m): e.append(([(al, [Fr(1)]+[Fr(0)]*m)] if al else [])+[(tau, [Fr(0)]+[gam+(1 if i == b else 0) for i in range(m)])])
    for sg in (1, -1): e.append([(g, [a]+[sg*c]*m)])
    mult = [1]*m+[N//2, N-N//2]; D = 1
    for r in e:
        for w, v in r:
            for z in v+[w]: D = math.lcm(D, z.denominator)
    def mat(r):
        M = np.zeros((d, d), dtype=object)
        for w, v in r: u = np.array([int(z*D) for z in v], dtype=object); M = M+int(w*D)*np.outer(u, u)
        return M                                       # = D^3 * A
    A = [mat(r) for r in e]; S = D**3; idx = list(range(m+2))
    if not brute: pass
    A2 = [M.dot(M) for M in A]; P = sum(k*M for k, M in zip(mult, A2)); T = sum(k*M.dot(P).dot(M) for k, M in zip(mult, A)); Q = sum(k*M.dot(M) for k, M in zip(mult, A2))
    ph = all(T[0, i] == 0 and Q[0, i] == 0 for i in range(1, d)); J = np.ones((m, m), dtype=int); T1 = T[1:, 1:]; off, dia = T1[0, 1], T1[0, 0]
    com = all(T1[i, j] == (dia if i == j else off) for i in range(m) for j in range(m)); ev = dict(phi=T[0, 0], eta=dia+(m-1)*off, std=dia-off); top = max(ev.values()); Wf = T[0, 0]-Q[0, 0]
    psd = True; ldls = 0
    if ldlt:
        for M in (A[0], A[-1], A[-2]):                  # exact LDL^T with zero pivots allowed only on zero rows (A_1 = A_0 up to a permutation)
            X = [[Fr(int(z)) for z in r] for r in M]
            for p in range(d):
                h = X[p][p]
                if h < 0 or (h == 0 and any(X[p][j] for j in range(p, d))): psd = False; break
                if h:
                    for i in range(p+1, d):
                        if X[i][p]: f = X[i][p]/h; X[i] = [u-f*v for u, v in zip(X[i], X[p])]
            ldls += 1
    F = lambda z: Fr(int(z), S**4); r = F(Wf)/F(top)
    return dict(n=n, d=d, params={k: str(v) for k, v in dict(m=m, N=N, gam=gam, tau=tau, a=a, c=c, g=g, al=al).items()}, phi_decouples=ph, T_is_S_m_invariant=com, T_eig={k: str(F(v)) for k, v in ev.items()}, top_is_phi=top == ev['phi'], W_phi=str(F(Wf)), exact_excess=str(r-1+Fr(1, n)), excess=float(r-1+Fr(1, n)), psd_exact_LDLT=psd, symmetric=all((M == M.T).all() for M in A), REFUTES=bool(ph and com and psd and r > 1-Fr(1, n)), seconds=round(time.time()-t0, 1))
def rank1mat(m, N, gam, tau, a, c):
    """class1 tau v_b v_b^T, class2 (a phi +- c 1)(..)^T : P,T,Q as explicit integer matrices from the vectors"""
    t0 = time.time(); gam, tau, a, c = map(Fr, (gam, tau, a, c)); n = m+N; d = m+1; D = math.lcm(*[z.denominator for z in (gam, tau, a, c)]); V = np.zeros((m+2, d), dtype=object)
    for b in range(m): V[b, 1:] = int(gam*D); V[b, b+1] += D
    V[m, 0] = V[m+1, 0] = int(a*D); V[m, 1:] = int(c*D); V[m+1, 1:] = -int(c*D)
    w = np.array([int(tau*D)]*m+[D]*2, dtype=object); k = np.array([1]*m+[N//2, N-N//2], dtype=object)   # A_i = w_i V_i V_i^T / D^3
    nn = (V*V).sum(1); S = lambda co: V.T.dot(co[:, None]*V); P = S(k*w*w*nn); T = S(k*w*w*(V*(V.dot(P))).sum(1)); Q = S(k*w**4*nn**3); T1 = T[1:, 1:]; off, dia = T1[0, 1], T1[0, 0]
    E = np.full((m, m), off, dtype=object); E[range(m), range(m)] = dia; com = bool((T1 == E).all()); dec = not T[0, 1:].any() and not Q[0, 1:].any(); ev = dict(phi=T[0, 0], eta=dia+(m-1)*off, std=dia-off); F = lambda z: Fr(int(z), D**12); top = F(max(ev.values())); W = F(T[0, 0]-Q[0, 0]); r = W/top
    return dict(n=n, d=d, params=dict(m=m, N=N, gam=str(gam), tau=str(tau), a=str(a), c=str(c)), phi_decouples=dec, T_is_S_m_invariant=com, T_eig={x: str(F(y)) for x, y in ev.items()}, top_is_phi=top == F(ev['phi']), exact_excess=str(r-1+Fr(1, n)), excess=float(r-1+Fr(1, n)), REFUTES=bool(dec and com and tau > 0 and r > 1-Fr(1, n)), seconds=round(time.time()-t0, 1))
def ratfam(m, N, x, p, q, den=2000, al=1, scale=None):
    """rational approximation of the family: |e_b+gam 1|^2 x = (1+gam m)^2/m"""
    x, p, q = map(float, (x, p, q)); s = p/(m*x); k = math.sqrt(m*x/(1-x))*math.sqrt((m-1)/m); f = k*math.sqrt(1/(m*(m-1)))*math.sqrt(m)   # solve (1+m gam)/sqrt m / |v| = sqrt x numerically
    lo, hi = -1/m, 10.
    for _ in range(200):
        g = (lo+hi)/2; v2 = 1+2*g+m*g*g; lo, hi = (g, hi) if (1+m*g)**2/m/v2 < x else (lo, g)
    gam = Fr(g).limit_denominator(den); v2 = 1+2*gam+m*gam**2; tau = Fr(math.sqrt(s)/float(v2)).limit_denominator(den); a = Fr(math.sqrt(1-q)).limit_denominator(den); c = Fr(math.sqrt(q/m)).limit_denominator(den*5); return gam, tau, a, c
def job(j):
    if j == 'irr100': return dict(claim='n=100: T=9820, W=9722', **report(80, 20, Fr(1, 9), Fr(243, 10), Fr(1, 10)))
    if j == 'irr52': return report(50, 2, Fr(1, 7), Fr(522, 5)*7/50, Fr(1, 250))
    if j == 'rat52':
        for den in (200, 1000, 5000, 50000):
            r = ratmat(50, 2, *ratfam(50, 2, Fr(1, 7), Fr(522, 5), Fr(1, 250), den))
            if r['REFUTES']: return r
        return r
    if j == 'rat100':
        for den in (20, 60, 200, 1000):
            r = ratmat(80, 20, *ratfam(80, 20, Fr(1, 9), 216, Fr(1, 10), den))
            if r['REFUTES']: return r
        return r
    if j == 'rank1':
        m, N = 256, 1800; r0 = report(m, N, Fr(1, 16), Fr(21, 10)*N/(m*Fr(1, 16)), Fr(1, 4), al=Fr(0))
        g, t, a, c = ratfam(m, N, Fr(1, 16), 2.1*N, Fr(1, 4), 500); r1 = rank1mat(m, N, g, t, a, c); r1['psd_note'] = 'each matrix is a positive multiple of v v^T (rank 1)'; return dict(irrational=r0, rational=r1)
    if j == 'xslip':                                  # the prompt's x=1/m
        return {n: dict(x_1_over_m=report(n-2, 2, Fr(1, n-2), Fr(203, 100)*n, Fr(1, 10**4))['top_is_phi']) for n in (52, 60, 100, 400)}
    if j == 'closed':
        import sympy as sp
        m, N, x, s, q = sp.symbols('m N x s q', positive=True); y = 1-q; n = m+N; p = m*s*x; Pf = m+N*y; Pe = p+N*q; wPw = y*Pf+q*Pe; Tf = m*Pf+N*y*wPw; Qf = m+N*y
        ident = sp.expand(Tf-n*Qf-N*q*(y*(p-2*N*y)-m*(1+y))) == 0
        M = m-1; f = x+(1-x)**2/(x*M); xs = 1/sp.sqrt(m); mn = sp.simplify(f.subs(x, xs)-2/(sp.sqrt(m)+1)) == 0; crit = sp.simplify(sp.diff(f, x).subs(x, xs)) == 0
        # q->0, p=2n(1+d): T_eta -> p^2 f(x) (T_phi -> n^2), T_std -> p s (1-x)/(...) ; need 4 f <1 <=> m>49
        bad = []
        for nn in range(51, 3001):                     # explicit witnesses, exact arithmetic, N=2 (n>=52)
            if nn < 52: continue
            mm = nn-2; xx = Fr(1, max(2, round(math.sqrt(mm)))); ok = False
            for th in (Fr(2004, 1000), Fr(201, 100), Fr(203, 100), Fr(21, 10)):
                for qq in (Fr(1, 100), Fr(1, 1000), Fr(1, 10**4)):
                    if report(mm, 2, xx, th*nn/(mm*xx), qq)['refutes']: ok = True; break
                if ok: break
            if not ok: bad.append(nn)
        return dict(identity_T_minus_nQ=ident, min_f_is_2_over_sqrtm_plus_1=mn, critical_point=crit, threshold='4*2/(sqrt(m)+1)<1 iff m>49', explicit_exact_check_n=[52, 3000], failures=bad)
    if j == 'conjS':
        A = [np.array([[1, 0], [0, 3]], dtype=object)*Fr(1)]+[np.array([[9, e], [e, 1]], dtype=object)*Fr(1, 10) for e in (3, -3)]; P = sum(a.dot(a) for a in A); Q = sum(a.dot(a).dot(a).dot(a) for a in A); T = sum(a.dot(P).dot(a) for a in A); W = T-Q
        S = lambda M: [[str(z) for z in r] for r in M]; top = W[0, 1] == 0 and W[0, 0] >= W[1, 1]
        return dict(W=S(W), Q=S(Q), T=S(T), e1_is_top_eigenvector_of_W=bool(top), W11=str(W[0, 0]), two_Q11=str(2*Q[0, 0]), S_violated=bool(top and W[0, 0] > 2*Q[0, 0]), k2_still_holds=bool(max(W[0, 0], W[1, 1]) <= Fr(2, 3)*max(T[0, 0], T[1, 1])) if T[0, 1] == 0 else None)
    if j == 'lemmaK':
        import sympy as sp
        u, z, k, n = sp.symbols('u z q n', positive=True); r = {}
        r['ch16_identity (8u^2+12u+3)^2-64u(1+u)^3=8u+9'] = sp.expand((8*u**2+12*u+3)**2-64*u*(1+u)**3-(8*u+9)) == 0
        h = z/(1+u)*(1+u**2*z/(1-z)); us = 1/sp.sqrt(z)-1; r['sharp: stationary u=z^(-1/2)-1'] = sp.simplify(sp.diff(h, u).subs(u, us)) == 0; r['sharp: value 2z^(3/2)/(1+sqrt z)'] = sp.simplify(h.subs(u, us)-2*z**sp.Rational(3, 2)/(1+sp.sqrt(z))) == 0
        g = 2*k**3/(1+k); d1 = sp.simplify(sp.diff(g, k)/(2*k)); r["g'(z)=q(3+2q)/(1+q)^2"] = sp.simplify(d1-k*(3+2*k)/(1+k)**2) == 0; r["d/dq g' = (3+q)/(1+q)^3 >0 (convex)"] = sp.simplify(sp.diff(d1, k)-(3+k)/(1+k)**3) == 0
        r['n g(1/n)=2/(sqrt n+1)'] = sp.simplify(n*g.subs(k, 1/sp.sqrt(n))-2/(sp.sqrt(n)+1)) == 0
        h2 = z/(1+u)+z**2*u**2/(1+u); r['weak: z=1/(u(u+2)) stationary'] = sp.simplify(sp.diff(h2, u).subs(z, 1/(u*(u+2)))) == 0; r['weak value at z=1/n: 2/(sqrt(n+1)+1)'] = sp.simplify(n*h2.subs(z, 1/n).subs(u, sp.sqrt(n+1)-1)-2/(sp.sqrt(n+1)+1)) == 0
        rng = np.random.default_rng(0); worst = {}                       # attack by random + gradient-free ascent
        for nn, d in ((2, 2), (3, 3), (4, 4), (4, 3), (6, 5), (9, 9)):
            def val(X): A = np.einsum('iab,icb->iac', X, X); P = np.einsum('iab,ibc->ac', A, A); T = np.einsum('iab,bc,icd->ad', A, P, A); return np.linalg.eigvalsh(P)[-1]**2/np.linalg.eigvalsh(T)[-1]
            b = 0
            for _ in range(4):
                X = rng.normal(size=(nn, d, d)); v = val(X); st = .5
                for it in range(4000):
                    Y = X+st*rng.normal(size=X.shape)*rng.random(X.shape)**4; w = val(Y)
                    if w > v: X, v = Y, w; st *= 1.3
                    else: st = max(st*.98, 1e-4)
                b = max(b, v)
            m = nn; x = 1/math.sqrt(m); fam = 1/(x+(1-x)**2/(x*(m-1))); worst['n%d d%d' % (nn, d)] = dict(search=round(b, 5), family=round(fam, 5), sharp_bound=round((math.sqrt(nn)+1)/2, 5), channel16_bound=round((math.sqrt(nn+1)+1)/2, 5))
        r['numeric'] = worst; r['no_violation'] = all(v['search'] <= v['sharp_bound']+1e-6 for v in worst.values()); return r
if __name__ == '__main__':
    r = job(sys.argv[1]); json.dump(r, open(OUT % sys.argv[1], 'w'), indent=1); print(sys.argv[1], json.dumps(r)[:1500], flush=True)
