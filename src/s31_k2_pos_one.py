"""One certificate for all 2 <= n <= 38: the word set of n = 38 with degree d.   usage: d drops [n0] """
from s31_k2_pos_cert import *; from s31_k2_pos_exact import cchoice
class One(Cert):
    def __init__(self, drop, d, n0=2, zero=ZERO0, cab=None):
        self.n0, self.n1, self.point = n0, 38, False; self.cab = a, b, k = cab or cchoice(n0, 38, 3e-5); cf = conf38(()); cf['D'] = (conf37(())['D'][0], [(1,)]); cf = apply(cf, drop)
        self.U = U = Gen(n0, 38, d, cf, (0, a/k, b/k), 8, zero); self.M = M = U.P.M; self.blk = [(B, m, s_, g) for B, (_, m, s_), g in zip(M.blocks, U.P.off, U.deg)]; self.ws = U.P.ws; self.off = U.off; self.nz = U.nz; self.S = max(g+2*max(B['l'])-B['e'] for B, m, s_, g in self.blk if m); self.co = [M.coef(w, (0, a, b), k) for w in self.ws]; self.build()
if __name__ == '__main__':
    t0 = time.time(); drop = [x for x in sys.argv[2].split('+') if x and x != '-']; C = One(drop, int(sys.argv[1]), int(sys.argv[3]) if len(sys.argv) > 3 else 2, zero=() if len(sys.argv) > 4 else ZERO0); tb = time.time()-t0; C.solve(1e-8, 75.); low = sorted((np.linalg.eigvalsh(A)[0], B['f']+('*' if B['sum'] else ''), st(B['mu']), r) for B, r, A in C.mats() if len(A))
    print(sys.argv[1], sys.argv[3:], C.U.sizes(), 'cost', C.U.cost(), 'unk', C.nz, 'eq', len(C.eq), 'cab', C.cab, 'res %.0e' % C.res, 't=%.3e' % C.t, C.status, 'low', [('%.0e' % x[0],)+x[1:] for x in low[:3]], 'build %.0fs' % tb, '%.0fs' % (time.time()-t0), flush=True)
