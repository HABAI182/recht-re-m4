"""Level 4 at n = 38 in the frame form, moment side.  min b.y  s.t.  Y_F = sum_w y_w C_(w,F) >= 0, sum tr Y_F = 1 ; the cone multipliers are the matrices M_F, margin = optimal value.
 usage: build | run item...   ; item = none or +-joined drops: S0:0123 (word) or S0/31 (shape)"""
from s31_k2_pos_sdp import *
N0 = 38; CP = SCR+r'\l4_coef.pkl'
W4 = [w for l in range(5) for w in rgs(l)]; A3 = [w for l in range(4) for w in rgs(l, 1)]; P3 = [w for l in range(4) for w in rgs(l)]
C38 = Fr(189267193, 10**8)
def build():
    M = Model(dict(S0=W4, Ak=A3, T=P2, P=P3)); ws = wordlist(8); out = []; cn = (0, 1); e1 = lambda x: pev(x, N0)
    for w in ws:
        # the P family enters as c*KP(u,v) n - (P part): keep the two parts apart
        full = {}; 
        for a, p in M.coef(w, (0, 1, 0), 1).items(): full[a] = [e1(p), 0]
        for a, p in M.coef(w, (0, 2, 0), 1).items():
            x = full.setdefault(a, [0, 0]); x[1] = e1(p)-x[0]                # x[0] at c = 1, x[1] = derivative in c
        out.append({a: v for a, v in full.items() if any(v)})
    pickle.dump(([dict(f=b['f'], c=b['c'], mu=b['mu'], h=b['h'], F=b['F'], l=b['l'], ker=b['ker'], e=b['e']) for b in M.blocks], ws, out), open(CP, 'wb'))
def load(): return pickle.load(open(CP, 'rb'))
def keepers(B, item):
    dw, ds = set(), set()
    for x in item.split('+'):
        if ':' in x: f, l = x.split(':'); dw.add((f, tuple(map(int, l))))
        elif '/' in x: f, l = x.split('/'); ds.add((f, tuple(map(int, l))))
    return [[] if (b['f'], b['mu']) in ds else [i for i, (p, _) in enumerate(b['F']) if (b['f'], p) not in dw] for b in B]
def assemble(data, item, c):
    """for every block: index list (without the empty word if ker) and the dense array C[i,j,w] in scaled variables"""
    B, ws, co = data; K = keepers(B, item); n = float(N0); n1 = len(ws); arr = []; pos = []
    for b, k in zip(B, K):
        k = [i for i in k if not (b['ker'] and i == 0)]; pos.append({i: q for q, i in enumerate(k)}); arr.append((np.zeros((len(k), len(k), n1)), k))
    y = [[float(pev(ffact(-b['h'], a), N0)) for a in b['l']] for b in B]
    for x, d in enumerate(co):
        s = n**(len(set(ws[x]))-2.)
        for (q, i, j), (g0, g1) in d.items():
            g = float(g0+(c-1)*g1)*s; b = B[q]; A, k = arr[q]; ps = pos[q]; l = b['l']; e = b['e']
            if g == 0 or (i not in ps and not (b['ker'] and i == 0)) or (j not in ps and not (b['ker'] and j == 0)): continue
            if not b['ker'] or i > 0: v = g*n**(e-l[i]-l[j])/2; A[ps[i], ps[j], x] += v; A[ps[j], ps[i], x] += v
            elif j > 0:
                for r in k: v = -g*y[q][r]*n**(e-l[r]-l[j])/2; A[ps[r], ps[j], x] += v; A[ps[j], ps[r], x] += v
            else:
                for r in k:
                    for t in k: A[ps[r], ps[t], x] += g*y[q][r]*y[q][t]*n**(e-l[r]-l[t])
    b = np.array([float(pev(target(w), N0))*n**(len(set(w))-2.) for w in ws]); return arr, b
def run(data, item, c=float(C38), tol=1e-9, tl=400.):
    arr, b = assemble(data, item, c); nw = len(b); rows, cols, vals = [], [], []; r = 1; cones = [clarabel.ZeroConeT(1)]; tr = np.zeros(nw); D = []
    for A, k in arr:
        m = len(k)
        if not m: D.append(None); continue
        d = np.maximum(np.abs(A).max(2).diagonal(), 1e-300)**-.5; D.append(d); A = A*d[:, None, None]*d[None, :, None]; tr += np.einsum('iiw->w', A)
        for j in range(m):
            for i in range(j+1): v = A[i, j]; nz = np.nonzero(np.abs(v) > 1e-14)[0]; rows += [r+j*(j+1)//2+i]*len(nz); cols += list(nz); vals += list(-v[nz]*(1. if i == j else 2**.5))
        r += m*(m+1)//2; cones.append(clarabel.PSDTriangleConeT(m))
    s = np.zeros(nw); np.maximum.at(s, cols, np.abs(vals)); s = 1/np.maximum(s, 1e-12); vals = np.array(vals)*s[cols]
    A = sparse.vstack([sparse.csc_matrix(tr*s), sparse.csc_matrix((vals, (np.array(rows)-1, cols)), shape=(r-1, nw))]).tocsc(); rhs = np.zeros(r); rhs[0] = 1; q = b*s; f = np.abs(q).max()
    st = clarabel.DefaultSettings(); st.verbose = False; st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = tol; st.max_iter = 200; st.time_limit = tl; st.max_threads = int(os.environ['OMP_NUM_THREADS'])
    o = clarabel.DefaultSolver(sparse.csc_matrix((nw, nw)), q/f, A, rhs, cones, st).solve(); z = np.array(o.z)*f; Ms = []; r = 1
    for (_, k), d in zip(arr, D):
        m = len(k); Z = np.zeros((m, m))
        for j in range(m):
            for i in range(j+1): Z[i, j] = Z[j, i] = z[r+j*(j+1)//2+i]*(1. if i == j else 2**-.5)
        r += m*(m+1)//2; Ms.append(Z*d[:, None]*d[None] if m else Z)
    return o.obj_val*f, str(o.status), arr, Ms, z[0]
if __name__ == '__main__':
    t = time.time()
    if sys.argv[1] == 'build': build(); print('built %.0fs' % (time.time()-t))
    else:
        data = load()
        for it in sys.argv[2:]:
            v = run(data, it); print(it, 'margin %.3e' % v[0], v[1], [len(k) for _, k in v[2]], '%.0fs' % (time.time()-t), flush=True); pickle.dump((it, v[0], v[1], [k for _, k in v[2]], v[3], v[4]), open(SCR+r'\l4_%s.pkl' % it.replace('/', '_').replace(':', '-').replace('+', ',')[:80], 'wb'))
