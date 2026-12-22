"""Choose, for each 5 x 5 block, the elimination order whose leading principal minors have the shortest coefficients."""
import json, itertools, sympy as sp
from sympy.polys.matrices import DomainMatrix as DM
n, s = sp.symbols('n s'); C = json.load(open('workspace/m5_certificate_exact.json'))['gram']; F = sp.QQ.frac_field(s)
for sg in 'UL':
    for b in ('A1_triv', 'A1_std'):
        G = C[sg][b]['gram']; X = DM([[F.from_sympy(sp.sympify(e).subs(n, s + 6)) for e in r] for r in G], (5, 5), F); sz = {(): 0}
        for k in range(1, 6):
            for I in itertools.combinations(range(5), k):
                a, _ = sp.fraction(sp.cancel(F.to_sympy(X.extract(list(I), list(I)).det()))); d = 0
                for f, _m in (sp.factor_list(a)[1] if a != 0 else []):
                    c = sp.Poly(f, s).all_coeffs()
                    if len(c) > 2: d += sum(len(str(x)) for x in c)
                sz[I] = d if a != 0 else 0
        best = sorted((sum(sz[tuple(sorted(p[:k]))] for k in range(1, 6)), p) for p in itertools.permutations(range(5)))
        print(sg, b, best[:3], 'json order', next(x for x in best if x[1] == (0, 1, 2, 3, 4)), {k: v for k, v in sz.items()}, flush=True)
