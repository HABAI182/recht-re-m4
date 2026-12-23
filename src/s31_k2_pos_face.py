"""Forced kernels: phase I for a few seconds, then the near-zero eigenvectors of each Bernstein matrix.   usage: tag n1 state wall"""
from s31_k2_pos_round import *
def blocks(C, x):
    for q, ((B, m, s, g), o) in enumerate(zip(C.blk, C.off)):
        k = m*(m+1)//2; j, i = np.tril_indices(m)
        for r in range(g+1): A = np.zeros((m, m)); A[i, j] = A[j, i] = x[o+r*k:o+(r+1)*k]; yield q, B, s, r, A
if __name__ == '__main__':
    np.set_printoptions(precision=4, suppress=True, linewidth=200)
    tag, n1, dr, wall = sys.argv[1], int(sys.argv[2]), drops(sys.argv[3]), float(sys.argv[4]); C = Cert(n1, dr, faces=FACE_U if 'face' in sys.argv else ()).solve(); R = Rounder(C); x, mn, it = center(C, R, wall=wall); print(C.U.sizes(), 'min eig %.1e' % mn, it)
    for q, B, s, r, A in blocks(C, x):
        if not len(A): continue
        w, V = np.linalg.eigh(A); t = [k for k in range(len(w)) if w[k] < 1e-6]
        if len(t) or r == 0: print(B['f']+'*'*(B['sum']*B['h']), st(B['mu']) or '0', 'r', r, 'low eig', ' '.join('%.0e' % z for z in w[:4]))
        for k in t: v = V[:, k]; print('    ', {st(B['F'][i+s][0])+'/'+''.join(map(str, B['F'][i+s][1][0][1])): round(float(z), 6) for i, z in enumerate(v/v[np.argmax(abs(v))]) if abs(z) > 1e-5})
