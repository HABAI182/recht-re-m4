"""Writes the certificate modules of AutoMath/WeakVarK2Pos from the two certificates of step 31.
 usage: python s36_k2pos_gen_lean.py [output folder]
 Side U: 2 <= n <= 37, variable s = n.  Side V: n = 38, variable s = n - 38, evaluated at s = 0."""
import json, os, sys, textwrap
WS = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'workspace')
OUT = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(WS), 'AutoMath', 'WeakVarK2Pos')
def add(p, q): return [(p[i] if i < len(p) else 0)+(q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))]
def mul(p, q):
    r = [0]*max(0, len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): r[i+j] += a*b
    return r
def scal(c, p): return [c*a for a in p]
def trim(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return p
def power(p, k):
    r = [1]
    for _ in range(k): r = mul(r, p)
    return r
def fall(a, k):                          # (s+a)(s+a-1)..(s+a-k+1)
    r = [1]
    for i in range(k): r = mul(r, [a-i, 1])
    return r
def ev(p, x): return sum(a*x**i for i, a in enumerate(p))
def lit(x): return '['+', '.join(map(lit, x))+']' if isinstance(x, list) else str(x)
def wrap(s, first='', ind='  '): return '\n'.join(textwrap.wrap(first+s, 100, subsequent_indent=ind, break_long_words=False, break_on_hyphens=False))
def feats(F): return '['+', '.join('⟨%s, [%s]⟩' % (lit(f['pat']), ', '.join('(%d, %s)' % (c, lit(p)) for c, p in f['terms'])) for f in F['feats'])+']'
def short(l):                            # breaks a long line at a space
    k = len(l)-len(l.lstrip()); out = []; ind = ' '*(k+4)
    while len(l) > 100:
        c = l.rfind(' ', k+5, 101); c = c if l[c+1] != '+' else l.rfind(' ', k+5, c); out.append(l[:c]); l = ind+l[c+1:]
    return '\n'.join(out+[l])
FILES = {}
def emit(name, imports, title, body, elab=True):
    s = 'module\n\n'+''.join('public import %s\n' % i for i in imports)+'\n'
    s = 'module\n\n'+''.join('public import %s\n' % i for i in imports)+'\n-- Only the check for a copyright header is disabled.\nset_option linter.style.header false\n\n' if not elab and 'Data' not in name else s
    s += '/-!\n%s\n-/\n\n' % title
    if elab: s += '-- The checks run one after the other, which bounds the memory.\nset_option Elab.async false\n\n'
    s += '@[expose] public section\n\nnamespace AutoMath.WeakVarK2Pos\n\nopen AutoMath.RechtReL7Core\n\n%s\nend AutoMath.WeakVarK2Pos\n' % body
    FILES[name] = '\n'.join(short(l) for l in s.split('\n'))
P = 'AutoMath.WeakVarK2Pos.'
SHAPE = lambda F: 'shape `%s`' % (''.join(map(str, F['shape'])) or '0')
KIND = {'S0': 'S', 'Ak': 'A', 'T': 'T', 'P': 'P'}
def side(X, d, var):
    n0, n1 = d['n0'], d['n1']; pt = n0 == n1; N = [0, 1] if not pt else [n0]; base = 0 if not pt else n0
    groups = {'S0': [], 'S1': [], 'S2': [], 'A': [], 'T': [], 'P': []}; info = []; L = {k: 0 for k in KIND}
    body = ''; stat = []
    for i, F in enumerate(d['families']):
        h, k, m = F['marks'], F['kernel'], len(F['w']); w = F['w']; g = len(F['B'])-1
        key = KIND[F['kind']]+(str(h) if F['kind'] == 'S0' else ''); nm = 'fam%s%d' % (X, i); groups[key].append(nm); L[F['kind']] = max([L[F['kind']]]+[len(f['pat']) for f in F['feats']])
        full = [[[A[max(a, b)][min(a, b)] for b in range(m)] for a in range(m)] for A in F['B']]
        if pt: M = [[[n0**(w[a]+w[b])*full[0][a][b]] for b in range(m)] for a in range(m)]; E = [ev(F['E'], n0)]
        else:
            bs = [mul(power([n1, -1], g-r), power([-n0, 1], r)) for r in range(g+1)]; E = trim(F['E']); M = []
            for a in range(m):
                row = []
                for b in range(m):
                    p = []
                    for r in range(g+1): p = add(p, scal(full[r][a][b], bs[r]))
                    row.append(trim(mul([0]*(w[a]+w[b])+[1], p)))
                M.append(row)
        y = None
        if k:
            cnt = [len({x for x in f['pat'] if x >= h}) for f in F['feats']]; assert cnt[0] == 0
            y = [fall(0, c) if not pt else [ev(fall(n0-h, c), 0)] for c in cnt]
            if not pt: y = [fall(-h, c) for c in cnt]
            r = []
            for b in range(m):
                p = []
                for a in range(m): p = add(p, mul(M[a][b], y[a+1]))
                r.append(trim(scal(-1, p)))
            z = []
            for b in range(m): z = add(z, mul(r[b], y[b+1]))
            M = [[trim(scal(-1, z))]+r]+[[r[a]]+M[a] for a in range(m)]
        body += '/-- The matrix of family %d. -/\ndef mat%s%d : PMat :=\n%s\n\n' % (i, X, i, wrap(lit(M), '  '))
        body += '/-- Family %d: kernel `%s`, %s, %d marked letters. -/\ndef %s : Fam where\n  c := %d\n%s\n  E := %s\n  M := mat%s%d\n\n' % (i, KIND[F['kind']], SHAPE(F), h, nm, F['c'], wrap(feats(F), '  feats := ', '    '), lit(E), X, i)
        info.append((i, F, m, k, w, g, full, y, h, nm, key)); stat.append((m, g+1))
    a, b, q = d['cut']; Q = [0]*d['S']+[d['q']] if not pt else [d['q']*n0**d['S']]; c0 = [a, b] if not pt else [a+b*n0]
    Q0 = mul(mul(Q, N), add(N, [-1])); LS = max(L['S0'], 0)
    body += '/-- The certificate for %s. -/\ndef cert%s : Cert where\n' % ('`2 ≤ n ≤ 37`, in the variable `s = n`' if not pt else '`n = 38`, at the point `s = 0`', X)
    for f, v in (('n₀', base), ('S₀', groups['S0']), ('S₁', groups['S1']), ('S₂', groups['S2']), ('A', groups['A']), ('T', groups['T']), ('P', groups['P']), ('LS', L['S0']), ('LA', L['Ak']), ('LT', L['T']), ('LP', L['P']), ('sq', lit(mul(N, N))), ('cut', lit(trim(mul(c0, N)))), ('q', q), ('Q', lit(Q)), ('Q₀', lit(trim(Q0)))):
        body += wrap(('[%s]' % ', '.join(v)) if isinstance(v, list) else str(v), '  %s := ' % f, '    ')+'\n'
    emit(X+'Data', [P+'Defs'], '# Certificate data for %s' % ('`2 ≤ n ≤ 37`' if not pt else '`n = 38`'), body, elab=False)
    # positivity
    rng = ' {s : ℝ} (ha : (2 : ℤ) ≤ s) (hb : s ≤ (37 : ℤ))' if not pt else ''; S = 's' if not pt else '0'
    pos = []
    for i, F, m, k, w, g, full, y, h, nm, key in info:
        t = '/-! ### Family %d -/\n\n' % i; pad = lambda T: [list(r)+[0]*(m-len(r)) for r in T]; NN = '(minorMat mat%s%d)' % (X, i) if k else 'mat%s%d' % (X, i)
        if not pt:
            for r in range(g+1):
                t += '/-- Coefficient matrix %d of family %d. -/\ndef co%s%d_%d : IMat :=\n%s\n\n' % (r, i, X, i, r, wrap(lit(full[r]), '  '))
                t += 'theorem sdd%s%d_%d : checkSDD %d co%s%d_%d\n%s = true := by\n  decide +kernel\n\n' % (X, i, r, m, X, i, r, wrap(lit(pad(F['T'][r])), '    ', '    '))
            bs = ', '.join('bern 2 37 %d %d' % (g-r, r) for r in range(g+1)); co = ', '.join('co%s%d_%d' % (X, i, r) for r in range(g+1))
            t += 'theorem bern%s%d : bernCheck %d %s %s\n%s\n%s = true := by\n  decide +kernel\n\n' % (X, i, m, NN, lit(w), wrap('['+bs+']', '    ', '    '), wrap('['+co+']', '    ', '    '))
        else:
            W = max(w); T = [[x*n0**(W-w[a]) for x in r] for a, r in enumerate(pad(F['T'][0]))]
            t += 'theorem sdd%s%d : checkSDD %d (coefMat 0 %s)\n%s = true := by\n  decide +kernel\n\n' % (X, i, m, NN, wrap(lit(T), '    ', '    '))
        if k: t += 'theorem ker%s%d : kerCheck %d mat%s%d\n%s = true := by\n  decide +kernel\n\n' % (X, i, m+1, X, i, wrap(lit(y), '    ', '    '))
        t += 'theorem pos%s%d%s : Fam.Pos %s %s := by\n' % (X, i, rng, nm, S)
        if not pt:
            core = 'posForm_of_bern bern%s%d\n    (Ts := [%s]) (by\n      simp only [sddAll, Bool.and_eq_true, and_true]\n      exact ⟨%s⟩)\n    (by\n      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]\n      exact ⟨%s⟩)' % (X, i, ', '.join('_' for _ in range(g+1)), ', '.join('sdd%s%d_%d' % (X, i, r) for r in range(g+1)), ', '.join('evalR_bern_nonneg ha hb _ _' for _ in range(g+1)))
            t += '  have h := %s\n' % core
            t += '  exact PosForm.of_kernel ker%s%d (le_trans (by norm_num) ha) h\n' % (X, i) if k else '  exact h\n'
        else: t += '  exact PosForm.of_kernel ker%s%d le_rfl (PosForm.of_point ⟨_, sdd%s%d⟩)\n' % (X, i, X, i) if k else '  exact PosForm.of_point ⟨_, sdd%s%d⟩\n' % (X, i)
        pos.append((len(t), t+'\n'))
    parts = []                           # distribute the families over modules
    for sz, t in pos:
        if parts and parts[-1][0]+sz < 45000: parts[-1][0] += sz; parts[-1][1].append(t)
        else: parts.append([sz, [t]])
    for j, (_, ts) in enumerate(parts): emit('%sPos%d' % (X, j), [P+X+'Data', P+'Check'], '# Positivity of the matrices for %s, part %d' % ('`2 ≤ n ≤ 37`' if not pt else '`n = 38`', j), ''.join(ts).rstrip()+'\n')
    # words
    M = d['words']; chk = 'chkPoly certU' if not pt else 'chkPoint certV'; mods = {}; DEPTH = var
    nodes = []
    def lab(k, x): return k if x < k else k+1
    def count(l, k): return 1 if l == 0 else sum(count(l-1, lab(k, x)) for x in range(k+1))
    def name(w, l): return 'walk%s%d_%s' % (X, l, ''.join(map(str, w)) or 'nil')
    def cuts(l): return max(1, sum(i <= L['S0'] and l-i <= L['S0'] for i in range(l+1)))
    leaves = []; inner = []
    def go(l, k, w):
        c = count(l, k)*cuts(len(w)+l)
        if c <= DEPTH: leaves.append((c, 'theorem %s : walk (%s) %d %d %s = true := by\n  decide +kernel\n\n' % (name(w, len(w)+l), chk, l, k, lit(list(w))))); return
        for x in range(k+1): go(l-1, lab(k, x), w+(x,))
        inner.append('theorem %s : walk (%s) %d %d %s = true := walk_succ (by\n  intro x hx\n  interval_cases x\n%s)\n\n' % (name(w, len(w)+l), chk, l, k, lit(list(w)), '\n'.join('  · exact %s' % name(w+(x,), len(w)+l) for x in range(k+1))))
    for l in range(M+1): go(l, 0, ())
    parts = []
    for c, t in leaves:
        if parts and parts[-1][0]+c <= 2*DEPTH: parts[-1][0] += c; parts[-1][1].append(t)
        else: parts.append([c, [t]])
    for j, (_, ts) in enumerate(parts): emit('%sWords%d' % (X, j), [P+X+'Data'], '# The word identity for %s, part %d' % ('`2 ≤ n ≤ 37`' if not pt else '`n = 38`', j), ''.join(ts).rstrip()+'\n')
    npos = len([f for f in FILES if f.startswith(X+'Pos')])
    b = ''.join(inner)+'theorem walks%s : ∀ l ≤ %d, walk (%s) l 0 [] = true := by\n  intro l hl\n  interval_cases l\n%s\n\n' % (X, M, chk, '\n'.join('  · exact walk%s%d_nil' % (X, l) for l in range(M+1)))
    lo = 2 if not pt else 38; sh = 2 if not pt else 0
    args = ' {n : ℕ} (h2 : 2 ≤ n) (h37 : n ≤ 37)' if not pt else ''; n = 'n' if not pt else '38'; sv = '(n : ℝ)' if not pt else '0'
    hs = '(sub_nonneg.mpr ha)' if not pt else '(by norm_num)'
    def goods(key, h): return 'List.forall_mem_nil _' if not groups[key] else '⟨'.join([''])+good_list(groups[key], h)
    def good_list(l, h):
        if not l: return 'List.forall_mem_nil _'
        i = l[0][4:]; return 'List.forall_mem_cons.mpr ⟨good_of_check %d (by decide +kernel) (m := %d) (by decide +kernel) %s\n      (by decide +kernel) %s (pos%s%s%s), %s⟩' % (sh, lo, 'h2' if not pt else 'le_rfl', hs, X, i, ' ha hb' if not pt else '', good_list(l[1:], h))
    b += 'theorem valid%s%s : Valid cert%s %s %s %d := by\n' % (X, args, X, n, sv, M)
    if not pt: b += '  have ha : ((2 : ℤ) : ℝ) ≤ n := by exact_mod_cast h2\n  have hb : (n : ℝ) ≤ (37 : ℤ) := by exact_mod_cast h37\n'
    b += '  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,\n    by decide +kernel, by decide +kernel, by decide +kernel, %s⟩\n' % ('coef_of_poly walksU _' if not pt else 'coef_of_point walksV')
    b += '  · simp [cert%s]\n' % X if not pt else '  · norm_num [certV]\n'
    for key, h in (('S0', 0), ('S1', 1), ('S2', 2), ('A', 1), ('T', 0), ('P', 0)): b += '  · exact %s\n' % good_list(groups[key], h)
    nw = len(parts); emit(X+'Cert', [P+'%sPos%d' % (X, j) for j in range(npos)]+[P+'%sWords%d' % (X, j) for j in range(nw)], '# The certificate for %s is valid' % ('`2 ≤ n ≤ 37`' if not pt else '`n = 38`'), b, elab=False)
    print(X, 'families', len(info), 'pos modules', npos, 'word modules', nw, 'bytes', sum(len(v.encode()) for f, v in FILES.items() if f.startswith(X)))
side('U', json.load(open(os.path.join(WS, 's31_k2_pos_uniform_2_37.json'))), 100)
side('V', json.load(open(os.path.join(WS, 's31_k2_pos_point_38.json'))), 100)
os.makedirs(OUT, exist_ok=True)
for f, v in FILES.items():
    p = os.path.join(OUT, f+'.lean'); v = v.replace('\n\n\n', '\n\n')
    if not os.path.exists(p) or open(p, encoding='utf-8').read() != v: open(p, 'w', encoding='utf-8', newline='\n').write(v)
print(len(FILES), 'files')
