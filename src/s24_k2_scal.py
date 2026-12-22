import random
def SCAL(i):
    """solver scalings n^(-a*letters + b*length/2 - z); index i selects a stream.  They affect only conditioning, never validity."""
    base = [(0, 0, 2), (.5, 0, 2), (.25, 0, 2), (1, 0, 0), (.5, .25, 1), (.75, .5, 1), (0, 0, 1), (1, .5, 1)]; r = random.Random(100+i)
    L = [base[i % len(base)]]+[(r.uniform(-.3, 1.1), r.uniform(-.2, .5), r.uniform(0, 2.2)) for _ in range(200)]
    return [('a%.2f b%.2f z%.2f' % q, (lambda p, q=q: float(38)**(-q[0]*len(set(p))+q[1]*len(p)/2-q[2]))) for q in L]
