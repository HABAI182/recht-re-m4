"""dense float64 check of the pair witnesses: no representation theory, all n matrices of size d built from the definition.  usage: files"""
import sys, json, torch, time
torch.set_default_dtype(torch.float64); dev = 'cuda'
for f in sys.argv[1:]:
    t0 = time.time(); J = json.load(open(f)); ev = lambda s: float(__import__('fractions').Fraction(s)); n = J['n']; g = [ev(x) for x in J['g']]; w = [ev(x) for x in J['w']]
    pairs = [(p, q) for p in range(n) for q in range(n) if p != q]; p = torch.tensor([x[0] for x in pairs], device=dev); q = torch.tensor([x[1] for x in pairs], device=dev); d = 1+len(pairs)
    def V(a):
        R = [torch.cat([torch.ones(1, device=dev), torch.where(p == a, g[0], torch.where(q == a, g[1], g[2]))])]
        for c in range(n):
            if c != a:
                v = torch.full((d-1,), w[6], device=dev)
                for m, x in ((p == a, w[2]), (q == a, w[3]), (p == c, w[4]), (q == c, w[5]), ((p == a) & (q == c), w[0]), ((p == c) & (q == a), w[1])): v = torch.where(m, x, v)
                R.append(torch.cat([torch.zeros(1, device=dev), v]))
        return torch.stack(R)
    Vs = [V(a) for a in range(n)]; P = torch.zeros(d, d, device=dev); T = P.clone(); Q = P.clone()
    for v in Vs: P += v.T@((v@v.T)@v)
    for v in Vs: T += v.T@((v@P@v.T)@v); G = v@v.T; Q += v.T@(G@G@G@v)
    lt = float(torch.linalg.eigvalsh(T)[-1]); lw = float(torch.linalg.eigvalsh(T-Q)[-1]); print(f.split('_')[-1], 'dense d =', d, 'lam_max(T) %.9f mu %.9f excess %.4e' % (lt, ev(J['mu']), lw/lt-(1-1/n)), '%.0fs' % (time.time()-t0), flush=True)
