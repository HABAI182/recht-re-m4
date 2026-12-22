import sys, time; from s27_sdp import *
R4 = {'S0': (0, 4, 0), 'Ak': (0, 3, 1), 'T': (0, 2, 0), 'P': (0, 3, 0)}
R35 = {'S0': (0, 4, 0), 'Ak': (0, 3, 1), 'T': (0, 2, 0), 'P': (0, 2, 0)}
if __name__ == '__main__':
    n = int(sys.argv[1]); fams = sys.argv[2].split(','); c = float(sys.argv[3]) if len(sys.argv) > 3 else ((n**.5+1)/2)**.5; a = (float(sys.argv[4]), 0.) if len(sys.argv) > 4 else (1., 0.); t = time.time()
    v = solve(n, fams, c, rng=R4, a=a); print(n, fams, 'c %.4f' % c, a, 'L4 margin %.3e' % v[0], v[1], [i[4] for i in v[3]], '%.0fs' % (time.time()-t), flush=True)
