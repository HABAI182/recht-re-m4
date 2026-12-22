"""Strict feasibility at one n after dropping representation types.  T3 forces T(1), P(2), P(11) to vanish (top degree words).  usage: n,.. """
import s27_fit as FT; from s27_uniform import *
F3 = T3|{('T', (1,)), ('P', (2,)), ('P', (1, 1))}
SETS = {'noA2': A2, 'F3': F3, 'F3A2': F3|A2, 'P2': {('P', (2,)), ('P', (1, 1))}, 'P2A2': {('P', (2,)), ('P', (1, 1))}|A2, 'T1': {('T', (1,))}}
if __name__ == '__main__':
    for n in map(int, sys.argv[1].split(',')):
        for s, d in SETS.items():
            for full in (0, 1):
                FT.DROPW = set() if full else DW; FT._CG.clear(); v = FT.solve([n], cfun, lambda n: [1.], drop=d); print(n, s, 'full' if full else 'small', 't=%.2e' % v[0], v[2], flush=True)
