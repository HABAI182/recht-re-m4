"""m=6 calibration: pruned L7 (words of length<=2 plus injective words of length 3), exact rational certificate.  usage: L|U n"""
import sys, time; from m6_exact_cert import *
side, n = sys.argv[1], int(sys.argv[2]); t0 = time.time(); full = cached('m6_L7', SPEC['L7']); blk = []
for nm, X, mk, mu, B, M in full:
    I = [i for i, (w, _) in enumerate(B) if len(w) <= 2 or len(set(w)) == len(w)]
    if I: blk.append((nm, X, mk, mu, [B[i] for i in I], [[M[i][j] for j in I] for i in I]))
blk = at_n(blk, n); tgt = {(): 1, (0, 1, 2, 3, 4, 5): (1 if side == 'L' else -1)*n**6}; sz = [len(x[2]) for x in blk]
if side == 'U': b, v = kernel(blk, n); blk, I, c = quotient(blk, b, v, 0)
t, G, st, D = center(blk, tgt, n); good = False
if t > 0:
    for bits in (30, 40, 50):
        H, ok, neq = round_exact(blk, tgt, G, bits); pv = [ldl(h) for h in H]; good = ok and all(p is not None and min(p) > 0 for p in pv)
        if good: break
print('m=6', side, n, 'pruned L7 blocks', sz, 'max', max(sz), 'margin %.2e' % t, st, 'EXACT PASS, residual zero on %d classes, bits %d' % (neq, bits) if good else 'no certificate', '%.1fs' % (time.time()-t0))
